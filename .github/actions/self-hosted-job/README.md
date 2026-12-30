# Self-hosted job admission

The action holds a numbered advisory lock for the entire job, including post
cleanup. It checks the owning job's process identity while waiting and holding.
Admitted work keeps its reservation until completion or cancellation.

Each action invocation creates a fresh `fork-admission.*` directory beneath
`RUNNER_TEMP`. Its keeper writes that directory's `admitted` marker only after
holding a slot and publishing its reservation. The action waits on that exact
path. Grant signaling never uses `TMPDIR`, so two runners on one host can share
either temporary root without admitting each other's jobs. The directory is
recorded in action state and removed by post cleanup, including checkout-cleanup
failure; admission failure also removes it. Existing job-temp cleanup is separate.

Workflow pins follow the implementation-commit-then-caller-update procedure used
by https://github.com/erniecohen/dafny/pull/596 and
https://github.com/erniecohen/dafny/pull/652. Keep the branches
`issue-782/admission-ageing` and `ci/small-job-admission` after their squash merge:
their history contains pinned implementation commits. Do not delete a branch
while either fork references that commit. Repository automatic branch deletion is
disabled, and scheduled scratch cleanup applies only to `scratch/**` branches.

Workspace preparation preserves a usable checkout's tracked files, object store,
index and shallow boundaries. It restores tracked edits, removes all untracked
and ignored outputs with `git clean -ffdx`, and drops old ref names to prevent
case-colliding refs from leaking across jobs. An unusable checkout is recreated.
Only the runner's repository directory is prepared; linked Git metadata is not
reused.

Workflow checkouts use `clean: false`, retaining checkout's incremental targeted
fetch and existing depth/ref settings. Each checkout is immediately followed by
`git clean -ffdx` in its own target directory, with the same condition when
conditional. This includes nested and historical comparison checkouts. Required
ancestry remains the responsibility of the targeted `fetch-refs` action.

Every admitted job sets `MSBUILDDISABLENODEREUSE=1` and
`UseSharedCompilation=false` in its environment, overriding runner defaults.
The always-run post action attempts `dotnet build-server shutdown` before
removing outputs and releasing admission. Shutdown is bounded and best effort,
including jobs where no SDK was installed.
Shutdown runs outside the checkout so `global.json` cannot select an absent SDK.

## Required policy

Every workflow passes these inputs from the corresponding repository variables,
without expression defaults. Missing or invalid policy fails at startup.
All memory quantities are MiB (1024 squared bytes).

| Input | Repository variable |
| --- | --- |
| `slots` | `SELF_HOSTED_JOB_SLOTS` |
| `reserve-mb` | `SELF_HOSTED_JOB_RESERVE_MB` |
| `default-peak-mb` | `SELF_HOSTED_JOB_DEFAULT_PEAK_MB` |
| `peak-min-samples` | `SELF_HOSTED_JOB_PEAK_MIN_SAMPLES` |
| `peak-history-days` | `SELF_HOSTED_JOB_PEAK_HISTORY_DAYS` |
| `probe-timeout-s` | `SELF_HOSTED_JOB_PROBE_TIMEOUT_S` |
| `slot-poll-s` | `SELF_HOSTED_JOB_SLOT_POLL_S` |
| `memory-backoff-s` | `SELF_HOSTED_JOB_MEMORY_BACKOFF_S` |
| `night-reserve-mb` (optional) | `SELF_HOSTED_JOB_NIGHT_RESERVE_MB` |
| `night-hours` (optional) | `SELF_HOSTED_JOB_NIGHT_HOURS` |
| `heavy-wait-max-s` (optional, 14400) | `SELF_HOSTED_JOB_HEAVY_WAIT_MAX_S` |
| `aged-wait-s` (optional, 1800) | `SELF_HOSTED_JOB_AGED_WAIT_S` |
| `aged-priority-max-s` (optional, 3600) | `SELF_HOSTED_JOB_AGED_PRIORITY_MAX_S` |

Sizes and times must be positive finite numbers. Slots and the minimum sample
count must be positive integers. Backoff is a nonempty JSON array of positive
finite seconds. `expected-peak-mb` is an optional positive finite caller peak.
`kind` is an exact registered key; workflows pass `ci:${{ github.workflow }}`,
matching the completed-history sampler's workflow convention. For workflows
with substantially different job sizes, declare the heavier job's expected peak
or coordinate a matching sampler kind change rather than silently pooling kinds.

## Waiting local admission clients

A waiting local admission client may atomically publish `heavy-waiting.<pid>.json`
in the shared admission lock directory. Its JSON object contains `pid`,
`declared_mb` (a positive integer), `expected_mb`, `source`, `project`, `kind`,
`started` and `waiting_since` (epoch seconds). The client removes its announcement
when admitted or when it gives up.

Before taking a CI slot, admission checks these announcements under the budget
mutex. A live, unexpired client that could start once the running jobs end
pauses new CI admission; existing jobs keep running. The wait reason logs its
PID, declared MiB and elapsed waiting seconds. Waiting releases the mutex, takes
no slot, and retries at `slot-poll-s`.

A client could start once the running jobs end if its `expected_mb` (or, without
one, its `declared_mb`) is at most

```
min(physical_mb, available_mb + sum(current_tree_rss_mb_j)) - reserve_mb
```

over the jobs that hold a slot or the agent reserve, with the terms of "Peak
selection and headroom". A job whose memory cannot be measured counts with its
expected peak. A client above that limit cannot start however long CI waits, so
it does not hold CI back, and each keeper logs that once. Admitting a CI job
leaves the limit about the same, since the job gives back what it takes. The
limit is computed anew at every attempt. If free or physical memory is unknown,
or a holder is unaccounted, every live client pauses CI.

The optional `heavy-wait-max-s` input reads repository variable
`SELF_HOSTED_JOB_HEAVY_WAIT_MAX_S`. An omitted or blank input defaults to 14400
seconds (four hours); a supplied value must be positive and finite. At that age
from `waiting_since`, an announcement is ignored, with an expiration notice
logged once per waiting announcement by each CI admission process. This bounds
priority for a live but stuck client. Dead PIDs, malformed announcements,
non-positive declared memory and invalid or future waiting timestamps are ignored.
No announcement is deleted by CI. Holder-sidecar accounting is unchanged, and
without waiting announcements the admission decisions and logs are unchanged.

## Priority of aged CI jobs

Waiting jobs poll independently, so without an order a job with a large expected
peak can be refused indefinitely while later, smaller jobs take the memory it
needs, and any job can wait indefinitely behind a stream of local admission
clients. A refused job therefore records its wait, and once it has waited long
enough the other CI jobs, and local clients that honor claims, yield to it until
it is admitted.

- **Clock.** The wait starts at the first refusal of any kind: slots, a waiting
  local client, budget, memory, an unaccounted holder, a yield or a busy mutex.
  Later refusals, of the same or another kind, do not restart it.
- **Record.** At its first refusal after the peak estimate and under the mutex
  the keeper atomically writes
  `ci-waiting.<pid>.json` in the lock directory: `pid`, `process_started` (its
  start time as `ps` prints it in the C locale and UTC), `project`, `kind`,
  `declared_mb`, `expected_mb`, `waiting_since` (the first refusal),
  `priority_since` (its latest claim, or null), `priority_until` (when that claim
  ends, or null) and `fits`. It is removed on
  admission, exit, SIGTERM and SIGINT; the next job to attempt admission removes
  the record of a keeper that was killed.
- **Claim.** A job is aged `aged-wait-s` after `waiting_since`. Under the budget
  mutex, the oldest aged job claims priority, ties going to the lowest PID. It
  claims before it checks for waiting local clients, so an unbroken stream of
  them cannot keep it from claiming.
- **Yield.** While a claim is in force every other CI job is refused with the
  reason `aged-waiter`, before it estimates its peak or takes a lock. It retries
  at `slot-poll-s`. Running jobs are not affected.
- **Bound.** A claim ends on admission, on exit, or after the claimant's
  `aged-priority-max-s`, at the `priority_until` of its record. Readers go by that
  time, and by their own setting only for a record without it.
  In the last case the job ages afresh from that moment, behind other aged jobs,
  and while it remains nobody claims for `aged-wait-s`, so other jobs run between
  windows. A job that ends during its claim leaves no such interval.
- **No claim that cannot succeed.** `fits` says whether physical memory less the
  job's expected peak leaves the reserve. A job that does not fit never claims,
  and others do not yield to it.

An aged job polls at `slot-poll-s` instead of backing off. Priority changes only
who yields: the aged job itself passes the same local-client, slot, budget,
memory and pressure checks as any other. Records that are malformed, dated in the
future, or whose PID is dead or belongs to another process are ignored. Jobs
pinned to an older action neither write nor honor these records. A local
admission client should wait, and remove its `heavy-waiting.<pid>.json`, while a
claim is in force; one that keeps its announcement still goes first. Use the same
two values in all repositories that share a lock directory.

## Peak selection and headroom

Configure these environment variables on the runner service:

- `ADMISSION_RSS_HISTORY`: full path to the local `rss.jsonl` file. Daily rotations
  alongside it, named `rss.jsonl.YYYYMMDD`, are also read. An unset, missing or
  unreadable history uses the required `default-peak-mb`; no home path is assumed.
- `ADMISSION_PROJECT`: registered project name for history matching. If absent,
  use the budget registration's project name, or the repository name when there
  is no host budget configuration.

A caller peak overrides history. Otherwise use completed jobs in the declared
lookback window, deduplicated by job key, with positive finite sampled peaks:
first matching project and kind, then matching kind across projects. Each group
needs `peak-min-samples` completed jobs. A known kind never falls back to the
project's mixed-kind distribution. With no kind, project-only history is eligible.
The p95 is the sorted value at index `round(0.95 * (n - 1))`, using Python's
round-to-even rule. Insufficient history uses `default-peak-mb`. The selected
peak, source, sample count, project and kind are logged. Sampled peaks are lower
bounds and p95 excludes the upper tail; neither is an upper-bound guarantee.
A waiting job reads the history again at most once a minute, since the estimate
covers days of completed jobs. Locks, slots, the budget, free memory and pressure
are checked on every attempt.

After acquiring a slot, bounded local probes read `memory_pressure -Q`,
`sysctl -n hw.memsize`, and `sysctl -n kern.memorystatus_vm_pressure_level`.
Admission requires known normal or warn pressure (1 or 2), and:

```
available_mb = free_percent / 100 * physical_bytes / 1048576
outstanding_j = max(0, expected_mb_j - current_tree_rss_mb_j)
available_mb - expected_peak_mb - sum(outstanding_j) >= reserve_mb
```

`reserve_mb` is `night-reserve-mb` when the host's local hour lies in
`night-hours`, a JSON `[start, end]` of distinct integer hours read as the
half-open window `[start, end)` that wraps midnight when `start > end`; otherwise
it is `reserve-mb`. The night inputs take effect only together: when either is
blank or absent the day reserve applies at every hour, and an invalid value fails
at startup.

Equality admits; critical (4), unknown pressure and unreadable probes refuse.
Free memory already accounts for current RSS. Charging only outstanding growth
avoids counting that RSS twice, while preventing several newly admitted jobs
from spending the same apparent headroom before they allocate their peaks.
The sidecar's `owner_pid` records the owning `Runner.Worker` passed to the keeper,
so its whole job tree is measured even after the keeper is orphaned when the main
action exits. Once a second the keeper checks that this process exists, and every 30
seconds it runs `ps` to notice a reused PID. Job steps can be siblings of the keeper. An unreadable tree
charges its full expected peak. An absent, invalid or dead `owner_pid` also charges
the full expected peak, without falling back to RSS from the holder PID. Growth
uses the same expected peak checked at admission, even when the independent registered declaration is larger. Holders
without `expected_mb` use their declaration.
This rule does not limit RSS or guarantee against unsampled spikes, reparented
processes, unmanaged work or background system growth.

## Small jobs

A job that only merges or compares files would wait for hours behind the growth
reserved by large jobs, and hold up everything that needs it. Such a job sets
`expected-peak-mb` to at most 400 and `small-job` to its display name. If the rule
above refuses it, it is still admitted when all of these hold:

- **Measured small.** No completed job of the same project, kind and name in the
  last 7 days of history peaked above 400 MiB. After one such peak, neither the
  declaration nor this rule applies: the job's peak comes from history.
- **Bounded together.** The expected peaks of the running small jobs, this one
  included, total at most 1024 MiB.
- **Room now.** Pressure is normal (1), and `available_mb - expected_peak_mb >=
  reserve_mb`. Only the other jobs' outstanding growth is left out.

Waiting local clients, priority claims, slots and the declared budget apply as
for any job. The log says `Admitting a small job on actual free memory`, and the
holder's sidecar has `"small": true`.

## Host-level declared budget

These existing runner environment variables retain the shared budget protocol:

- `ADMISSION_RUNNERS_JSON`: path to a JSON object with positive integer fields
  `studio_ci_budget_mb` (shared declared-memory budget) and `admission_slots`
  (maximum eligible numbered locks). Memory policy comes from the required
  action inputs; the old percentage-floor configuration is no longer used.
- `ADMISSION_PROJECTS_DIR`: directory of JSON registrations, each with a nonempty
  `name`, exact repository membership in `repos`, and `peak_mb`. Peaks are a
  positive integer or a nonempty map of exact kind keys to positive integers;
  underscore-prefixed entries are annotations. Exactly one registration must
  match `GITHUB_REPOSITORY`. Unknown kinds use the project's largest declaration.
- `ADMISSION_LOCK_DIR`: optional shared lock directory, retaining the existing
  user-cache default. All cooperating producers must use the same directory.
  An empty value is an error.

Both budget configuration paths must be set together. Partial, empty, unreadable
or invalid configuration fails. With neither present, headroom and growth still
apply, with the expected peak recorded as the declaration rounded up to MiB.
There is no slots-only fallback. Configuration and registrations are read on
every attempt; slots are clamped to the current host cap. Requests larger than
the entire declared budget fail immediately. Live declarations plus the incoming
registered declaration must fit the budget independently of the headroom rule.

## File protocol and rollout

Every attempt exclusively locks `budget.lock` nonblocking, then one
`active.lock.N`. CI never takes `agent-reserve.lock`. Accounting includes every
occupied numbered lock, including old high indices. Free numbered locks' sidecars
are ignored. The agent reserve is never acquired, even to probe it: its sidecar
is read without locking. Live reserve metadata is counted conservatively until
removed, even if its lock is already free; missing or dead reserve metadata is
ignored. A reserve held without a sidecar does not block CI by itself: memguard
closes CI admission by holding every numbered CI slot as well. Malformed reserve
metadata and occupied numbered locks with missing, malformed or dead-PID metadata
refuse admission; their size is never guessed.

Before releasing the mutex, admission atomically replaces `<holder-lock>.json`
from a same-directory temporary file. Its object contains `pid` (the positive PID
of the process holding the flock, namely the admission keeper), `project`, `kind`,
`declared_mb` (positive integer), `expected_mb` (positive finite number), and
`started` (positive Unix timestamp in seconds). The additive `owner_pid` field
is the owning `Runner.Worker` PID for CI RSS accounting. Shared protocol readers
continue using `pid` as the holder; they need not require `owner_pid`. Older
sidecars lacking it remain budget-accounted and receive no RSS credit.
Only after publication may the ready marker appear. The holder lock remains
held until job completion; metadata is unlinked before unlocking. Lock files
are never removed, and neither lock descriptor survives exec.

Refused attempts release both locks before waiting. Slot/mutex waits use
`slot-poll-s` and reset memory backoff, as do yields to an aged job. Unaccounted-holder waits use the same
slot interval, including the transient unlink-before-unlock release gap. Cleanup
keeps that order so an old holder cannot delete a successor's sidecar. Budget
and memory refusals use `memory-backoff-s`, capped at its last element. Waits check cancellation
and owner identity at least each second and remain within the job timeout.
Aged jobs poll at `slot-poll-s` whatever the reason.
Reasons are logged when they change; memory diagnostics include available,
expected, outstanding, reserve and pressure. Admitted jobs are never stopped
because a later sample or configuration changes.

This replaces `min-free-percent` / `max-pressure` and the corresponding
`SELF_HOSTED_JOB_MIN_FREE_PERCENT` / `SELF_HOSTED_JOB_MAX_PRESSURE` variables.
Coordinate rollout: drain and stop old holders **and waiters** across producers,
set all required repository variables and runner environment paths, deploy
compatible producers, and pin workflows to the reviewed action commit. Old
queued runs retain old pinned actions; new variables alone cannot upgrade them.
Changing the shared lock directory also needs a coordinated drain. This change
does not apply settings, alter slot capacity, restart services or deploy policy.

Offline tests use the normal bookkeeping command:
`python3 -m unittest discover -s .github/review -p 'test_*.py'`.
Serial negative controls run with `python3 .github/review/admission-mutations.py`.
