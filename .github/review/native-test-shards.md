# Native integer-bitwise regression shards

The twelve `git-issue-193-native-*` control drivers accept `--widths 8,16,32,64`
(the default) or any nonempty subset. The lit entry points select one width each.
Both resolver modes, additional-axiom variants, positive clients, inhabited false
controls, invalid callers, runtime vectors and mutation modes remain available.
Verification limits and solver options are unchanged.

A native proof module belongs to its named width. Other support modules and
narrow helper widths belong to the width-8 shard. The shared option-off check
also runs there once. Included proof bodies are partitioned along with clients;
merely partitioning the callers would leave most of the repeated work intact.
Generated control files keep their original declarations and line numbers.
Boogie's repeated `/proc` filters select their bodies without rewriting proofs
or changing any contracts. `/noProc` exclusions remove indexed-name prefix
overlaps; a guard rejects exclusions that could remove a selected member. Each shard checks its exact error-line set and its
passed/failed scope counts by width. The catalog fingerprints the input closure
so an input change requires an explicit recount. Runtime scaffolding is generated
per width; its arithmetic oracle vectors are unchanged.

`native-test-shards.py compare ORIGINAL_OUTPUT SHARD_OUTPUT...` compares the
complete assertion-batch/outcome multisets, the shared option-off check, and runtime
oracle vectors. Run it separately for each additional-axiom variant. Both the
old drivers' CSV directories and the new output directories are accepted.
It checks duplicate records as well as omissions.

To refresh `native-test-shard-scopes.json`, run each driver without `--widths`,
using the same options as its lit entry points. Then run:

```sh
python3 .github/review/native-test-shards.py catalog \
  issue193-native-bits work/bits \
  issue193-native-bridges work/bridges
# Supply DRIVER OUTPUT pairs for every family, including both variants where used.
```

The catalog contains logical counts and input fingerprints only. Scope records
in `coverage.json` and existing CSV files provide the full comparison evidence.

`test_native_test_shards.py` additionally compares all 1,212 mutation-site,
mutated-input and option records against the union of the four width selections.
Its AST recorder executes source generation only, blocks subprocess execution,
and establishes no mutant kills or verification results. The existing driver
mutation gates still run real verification when `--mutations-only` is selected.

Each replacement lit file has its own `regressions.d` fragment. The ten families
whose first command is `%verify` also have width-specific rows in both expected
verdict tables. Bridges and shifts begin with a control driver and therefore have
no verify-first verdict rows, matching the original entries.
