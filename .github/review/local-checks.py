#!/usr/bin/env python3
"""List pull-request jobs and replay their checks in the current checkout."""

import argparse
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import re
import shlex
import subprocess
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = ROOT / '.github/workflows'
REVIEW = 'review.yml'
OBLIGATION = 'obligation-proofs.yml'
DECREASES = 'decreases-order.yml'


@dataclass
class Step:
    name: str
    run: str
    uses: str
    fields: str


@dataclass
class Job:
    fields: str
    steps: dict
    env: dict


def scalar(value):
    value = value.strip()
    if len(value) >= 2 and value[0] == value[-1] and value[0] in "'\"":
        return value[1:-1]
    return value


def field(body, key):
    match = re.search(rf'(?m)^{key}:[ \t]*(.*)$', body)
    return match[1] if match else ''


def env_block(body):
    match = re.search(r'(?m)^env:[ \t]*\n((?:^  .*\n?)*)', body)
    return dict(re.findall(r'(?m)^  (\w+): (.*)$', match[1])) if match else {}


def workflow_jobs(source):
    """Read the block layout used by these workflows, as the runner audit does."""
    mapping = re.search(r'(?m)^jobs:\s*\n((?:[ \t].*\n?|\n|#.*\n?)*)', source)
    if not mapping:
        raise ValueError('Expected a block jobs mapping')
    jobs = {}
    workflow_env = env_block(source)
    for job in re.split(r'(?m)(?=^  \S)', mapping[1]):
        if not job.strip() or job.lstrip().startswith('#'):
            continue
        match = re.match(r'  ([\w-]+):[ \t]*(?:#.*)?\n', job)
        if not match:
            raise ValueError(f'Unsupported job layout: {job.splitlines()[0]}')
        header, *entries = re.split(r'(?m)^      - ', job[match.end():])
        if re.search(r'^    steps:', header, re.M) and not entries:
            raise ValueError(f'Unsupported steps layout: {match[1]}')
        steps = {}
        for entry in entries:
            first, _, rest = entry.partition('\n')
            # Keep the dash's first key at the same level as subsequent keys.
            body = '        ' + first + '\n' + rest
            body = re.split(r'(?m)^ {0,7}\S', body, maxsplit=1)[0]
            fields = re.sub(r'(?m)^ {8}', '', body)
            run = field(fields, 'run')
            if run == '|':
                block = re.search(r'(?m)^run: \|\n((?: {2}.*\n?|\n)*)', fields)
                run = textwrap.dedent(block[1]).strip()
            elif run.startswith(('>', '|')):
                raise ValueError(f'Unsupported run scalar in {match[1]}: {first}')
            uses = field(fields, 'uses')
            if not run and not uses:
                raise ValueError(f'Expected run or uses in {match[1]}: {first}')
            name = scalar(field(fields, 'name')) or (f'uses: {uses}' if uses else f'run: {run}')
            if name in steps and run and (name not in INFRASTRUCTURE or run != steps[name].run):
                raise ValueError(f'Ambiguous step in {match[1]}: {name}')
            steps[name] = Step(name, run, uses, fields)
        fields = textwrap.dedent(header)
        jobs[match[1]] = Job(fields, steps, {**workflow_env, **env_block(fields)})
    return jobs


def inventory(sources):
    selected = set()
    for name, source in sources.items():
        trigger = re.search(r'''(?m)^['"]?on['"]?:([^\n]*)(\n(?:[ \t#].*\n|\n)*)''', source)
        if trigger and (re.search(r'\bpull_request\b', trigger[1]) or
                        re.search(r'''(?m)^  ['"]?pull_request['"]?:''', trigger[2])):
            selected.add(name)
    # Include the dispatch-only comparison explicitly requested for local use.
    selected.add(DECREASES)
    jobs = {}
    while selected:
        workflow = min(selected)
        selected.remove(workflow)
        if any(name == workflow for name, _ in jobs):
            continue
        for job, definition in workflow_jobs(sources[workflow]).items():
            jobs[workflow, job] = definition
            uses = field(definition.fields, 'uses')
            if uses.startswith('./.github/workflows/'):
                selected.add(Path(uses).name)
    return jobs


def load_sources():
    return {path.name: path.read_text()
            for path in sorted([*WORKFLOWS.glob('*.yml'), *WORKFLOWS.glob('*.yaml')])}


def rows(table):
    """Job headings followed by exact workflow step names."""
    result = {}
    for line in table.strip().splitlines():
        if not line.strip():
            continue
        if line.startswith('    '):
            result[key].append(line.strip())
        else:
            workflow, job = line.split('/')
            key = (workflow + '.yml', job)
            result[key] = []
    return result


# Each job is explicitly inventoried here or in CI_ONLY below. These names are
# also used to retrieve executable shell blocks, so a renamed step fails closed.
LOCAL = rows("""
review/tree
    Controls for the tree matching
review/build
    Check Python version
    CI event guards, regression partition, parity and comparison bookkeeping
    Check the packaged standard libraries
review/suite
    Verify
    Record per-program resource counts and headroom
review/verdicts
    Merge and summarise
    Compare with the expected verdicts
review/verification-batch
    Exercise fresh requests and cold input invalidation
review/resolver
    Test axiom gate and resource reporting
    Test matrix runner
    Resolve manifest in both modes
review/stdlib
    Verify
    Resolve the library's examples
    Verify the Dafny sources of the runtime
    Check the main and orders library binaries
    Check target-specific library binaries
    Record per-program resource counts and headroom
    Compare with the expected verdicts
review/axiom-resources
    Report enabled versus disabled resource counts
review/regression-shards
    Cardinality and extended-newtype lifecycle tests
    Worker resolution and front-end profile integration
    Resolution and cardinality tests with Debug contract assertions
    Pipeline unit tests with Debug contract assertions
    Check that the shards partition the named regressions
    Run the tests named in .github/review/regressions.d/
    Operator selection cloning and safe symbolic rename
    JavaScript prototype default eligibility
    The IDE reports override checks that refining modules make, in its diagnostics and its gutter, each member's warnings once, and a member's status only once all its checks are prepared (issues 404, 423, 424 and 433)
    Batch requests reuse resolution and create fresh proof tasks
    A module window reports what one module at a time reports (#241)
    Memory releases of a one-shot run change no result (#241)
    Stable source contracts preserve exact client translation
    Reverified replacements preserve exact client Boogie and SMT
    Literal identities are option guarded and local to each module
    Python generated ancestor initialization controls
    Function-result representation controls
    Obligation lowering inventory and structural comparisons
    Backend-neutral work and Boogie preparation controls
    Wide resource reporting and small-count formatting controls
    B3 transport protocol, solver shim, worker, the experimental backend end to end, and adversarial process controls
    The experimental B3 backend's lowering on Boogie programs (call outputs, dropped axioms, identity functions), and its option inventory
    The language server verifies each project with its backend, no verification cache crosses backends, and the B3 joins and program verification (issue 126)
    The checked B3 snapshot that the worker runs verifies
    Persistent task cache storage, lifecycle and option inventory
    Translation snapshots match default Boogie and raw solver commands
    Translation snapshots preserve reports, coverage and resource counts
    Editor obligation option changes invalidate verification results
    Editor option changes invalidate verification results
    The gutter does not mark a line verified while a member on it is pending (issue 426)
    Member invariants in the editor (issue 105)
    Cancelling editor verification leaves work stale without an internal error
review/resolver-tests
    Persistent IDE cache native evidence and lifecycle
    Test redirecting dependencies, numeric ancestry and recovery scopes
    Test newtype-cycle edits in both resolver modes
    Test cached inherited members and rotations after edits
    Test editor parse and resolution caching
    Test code actions
review/integer-bitwise-reference
    Prove bodies, measure width clients and reject live false controls
    Check fixed references, bootstrap and live unfolding controls
review/finite-support
    Check packaged translation and conditional boundary
review/statement-conclusions
    Run the fixtures with --statement-expression-conclusions on and off
review/binaries
    Zip
obligation-proofs/tree
    Controls for the tree matching
obligation-proofs/shard
    Run the shard
decreases-order/build
    Check comparison bookkeeping
    Check old-source versus legacy byte identity
decreases-order/suite
    Record suite verdicts, proof outcomes and resources
decreases-order/std
    Record standard-library verdicts and resources
decreases-order/report
    List every changed verdict and resource totals
review/javascript-runtime
    Boundary, identity, differential and related-helper checks
issue241-pipeline-profile/profile
    Profile
    Job summary
issue211-std/core
    Build the core and the expanded core, and load them into clients
    Produce and admit the checked common and target catalog
issue211-census/census
    Census of the integration tests
    Census of the standard library
""")


# Shared, exact infrastructure step names. New command steps require review.
INFRASTRUCTURE = {
    'Yield to interactive work': 'Requires the Actions worker parent and its niceness policy.',
    'Create job temporary directory': 'Allocates Actions runner scratch via GITHUB_ENV.',
    'Remove job temporary directory': 'Cleans Actions runner scratch after the job.',
    'Remove untracked checkout state': 'Would delete files in the working checkout.',
    'Boogie packages': 'Provision the pinned packages before building a local product or harness.',
    'Unpack Dafny': 'CI artifact handoff is replaced by the supplied local product.',
    'Install the Go import formatter': 'Installs a build dependency outside the checkout.',
    'JavaScript runtime dependency': 'Install the workflow’s pinned npm dependency beforehand.',
    'Rust toolchain': 'Installs a toolchain and modifies the Actions environment.',
}

ACTIONS = {
    'actions/checkout@v4': 'Uses the existing checkout.',
    'actions/setup-dotnet@v4': 'Requires locally provisioned .NET runtimes.',
    'actions/setup-java@v4': 'Requires a locally provisioned JDK.',
    'actions/setup-go@v5': 'Requires a locally provisioned Go toolchain.',
    'actions/setup-node@v4': 'Requires locally provisioned Node.',
    'actions/upload-artifact@v4': 'Uploads to a GitHub run.',
    'actions/download-artifact@v4': 'Downloads from a GitHub run.',
    'actions/cache/restore@v4': 'Restores a GitHub cache.',
    'actions/cache/save@v4': 'Publishes a GitHub cache.',
    'actions/github-script@v7': 'Uses GitHub run metadata and an Actions API token.',
    './.github/actions/setup-dotnet': 'Requires a locally provisioned SDK and runtimes.',
    './.github/actions/fetch-refs': 'Fetches refs selected by the Actions event.',
    './.github/actions/host-artifact': 'Transfers CI artifacts between jobs.',
}


def action_reason(uses):
    if re.fullmatch(r'erniecohen/dafny/\.github/actions/self-hosted-job@[a-f0-9]{40}', uses):
        return 'Uses self-hosted admission, accounting and post-job cleanup.'
    return ACTIONS.get(uses)


# Exact exclusions for job-specific steps. Include inapplicable PR branches,
# too, so changes there cannot fall out of the inventory silently.
CI_ONLY = rows("""
decreases-order/build
    Build candidate and pre-fix product with identical version metadata
    Pin solver
    run: tar -C out -czf candidate.tar.gz candidate
decreases-order/suite
    run: mkdir -p out && tar -C out -xzf candidate.tar.gz
    Pin solver
decreases-order/std
    run: mkdir -p out && tar -C out -xzf candidate.tar.gz
    Pin both solvers
issue211-census/census
    Build
issue211-contracts/milestone-scope
    Scope milestone identity checks
issue211-contracts/products
    Build under identical display metadata
issue211-contracts/identity
    Pin solver and prepare executables
    Compare exact outputs and resource units under matching options
issue211-std/core
    Build Dafny
    Install Z3 5.1.0
    Embed the checked catalog and validate selection and backends
issue241-pipeline-profile/profile
    Build
    Z3
obligation-proofs/tree
    Look for a verified run of this tree
obligation-proofs/shard
    Z3 5.1.0
    Build the test harness
obligation-proofs/verdict
    Judge the shards
    Marker for this tree
review/canonical-map-comparison
review/character-representation-comparison
review/tree
    Look for a verified run of this tree
review/milestone-scope
    Scope milestone identity checks
review/operators-disabled
review/decreases-order-comparison
review/build
    Version
    Build
    Check the version it reports
    Pack
    Select host build handoff
review/suite
    Z3
    Re-prove a sample of the restored cache with a fresh solver
    Re-verify the cached programs from the cache
review/verification-batch
    Pinned solver
review/default-comparison
    Runtime for the source generator in the same isolated root
    Record fixed environment and build both source revisions
    Pin both solvers
    Check comparison bookkeeping
    Record A1 B1 B2 A2 without changing verdict baselines
review/resolver
    Record known unresolved cases separately
review/stdlib
    Z3
review/javascript-runtime
    Runtime dependency
    Before and after helper costs
review/regression-shards
    The solvers the tests expect
    Build the test harness
review/regressions
    Every shard succeeded
review/regressions-linux
    Harness solver and Boogie packages
    Build the harness
    Check the regression partition and run Linux-specific tests
    Check persistent result replay with the Linux native dependency closure
review/resolver-tests
    Build resolver and language-server tests
    Z3 for incremental bitvector verification
review/finite-support
    Pinned solver
review/statement-conclusions
    Pinned solver
review/integer-bitwise-reference
    Check historical M1 identity
    Pinned solver
review/binaries
    The tag must name this tree's version
    Check Python version
    Install Z3 5.1.0 for catalog production and release checks
    Bootstrap the self-contained verifier
    Produce the complete checked catalog with the release verifier
    Publish with all checked bundles required
    Check it runs and verifies
    Package the B3 worker for macOS
    Rebuild and compare the macOS B3 worker
    Verify the macOS B3 installation offline
    Cross-publish and inspect the Linux x64 archive
review/verdict
    Judge the jobs
    Marker for this tree
review/release
    Sums
    Create the release
review/parity-linux
review/parity-macos
review/parity-report
    Record verdicts, resources, completeness and job wall times
operators-m1-off/binaries
    Build the pinned starting product and candidate with identical version metadata
operators-m1-off/compare
    Unpack binaries and checksum-pinned solver
    Compare literal bytes, verdicts and resource vectors
platform-parity/build
    Version
    Build
    Check the version it reports
    Check the packaged standard libraries
    Pack
platform-parity/suite
    Z3
    Verify
    Record per-program resource counts and headroom
platform-parity/stdlib
    Z3
    Verify
    Record per-program resource counts and headroom
platform-parity/regressions
    The solvers the tests expect
    Build the test harness
    Cardinality resolver and translation admission tests
    Run the tests named in .github/review/regressions.d/
    Batch requests reuse resolution and create fresh proof tasks
    A module window reports what one module at a time reports (#241)
    Literal identities are option guarded and local to each module
    Obligation lowering inventory and structural comparisons
    Editor obligation option changes invalidate verification results
    Editor option changes invalidate verification results
platform-parity/resolver-tests
    Build resolver and language-server tests
    Test redirecting dependencies, numeric ancestry and recovery scopes
    Test newtype-cycle edits in both resolver modes
    Z3 for incremental bitvector verification
    Test cached inherited members and rotations after edits
typeencoding-a/build
    Check comparison bookkeeping
    Build candidate and pre-fix product with identical version metadata
    Pin solver
    Check old-source versus legacy byte identity
    Character preservation and false controls
    Infinite-carrier character model
    Replay erased negative character contexts
    run: tar -C out -czf candidate.tar.gz candidate
typeencoding-a/suite
    run: mkdir -p out && tar -C out -xzf candidate.tar.gz
    Pin solver
    Record suite verdicts, proof outcomes and resources
typeencoding-a/std
    run: mkdir -p out && tar -C out -xzf candidate.tar.gz
    Pin solver
    Record standard-library verdicts and resources
typeencoding-a/report
    List every changed verdict and resource totals
typeencoding-map/build
    Check comparison bookkeeping
    Build candidate and pre-fix product with identical version metadata
    Pin solver
    Check old-source versus legacy byte identity
    Iset equality and false controls
    Replay erased negative iset contexts
    run: tar -C out -czf candidate.tar.gz candidate
typeencoding-map/suite
    run: mkdir -p out && tar -C out -xzf candidate.tar.gz
    Pin solver
    Record suite verdicts, proof outcomes and resources
typeencoding-map/std
    run: mkdir -p out && tar -C out -xzf candidate.tar.gz
    Pin solver
    Record standard-library verdicts and resources
typeencoding-map/report
    List every changed verdict and resource totals
""")


CI_JOB_REASONS = {
    'default-comparison': 'Manual frozen-environment comparison with separately built revisions.',
    'decreases-order-comparison': 'Manual CI routing; use decreases-order for local replay.',
    'canonical-map-comparison': 'Branch-specific experiment with pinned historical builds.',
    'character-representation-comparison': 'Branch-specific experiment with pinned historical builds.',
    'operators-disabled': 'Branch-specific experiment with a pinned starting product.',
    'release': 'Tag-only GitHub release creation.',
    'regressions-linux': 'Requires a qualified Linux/native dependency environment; disabled in PR CI.',
    'regressions': 'Aggregates the Actions regression matrix results.',
    'verdict': 'Aggregates Actions job results and records the reusable verification marker.',
    'milestone-scope': 'Uses the PR event’s exact base and head to scope milestone jobs.',
    'integer-bitwise-reference': 'Historical milestone probe driven by PR scope and a pinned reference checkout.',
    'products': 'Requires the event-selected historical source and a matched pair of builds.',
    'identity': 'Requires the event-selected pair of products and their artifact handoff.',
}

CI_STEP_REASONS = {
    'Look for a verified run of this tree': 'Queries prior GitHub runs and their verification markers.',
    'Check the version it reports': 'Compares the release build against CI’s version output.',
    'Version': 'Fetches the upstream tag and emits version metadata for dependent jobs.',
    'Pack': 'Build artifact packaging and distribution checks use the CI publish layout.',
    'Select host build handoff': 'Selects transport for Actions jobs.',
    'Re-prove a sample of the restored cache with a fresh solver': 'Requires a GitHub cache and CI run-number seed.',
    'Re-verify the cached programs from the cache': 'Push-only check of the cache published by CI.',
    'Record known unresolved cases separately': 'Requires the manual scratch-branch probe input.',
    'Runtime dependency': 'Install the pinned bignumber.js package before running the JavaScript check.',
    'Before and after helper costs': 'Fetches a historical revision for an opt-in benchmark.',
    'Embed the checked catalog and validate selection and backends': 'Requires republishing a product with the checked catalog.',
    'Cross-publish and inspect the Linux x64 archive': 'Release packaging job; its Boogie check is available as boogie-provenance.',
}


def exclusion(workflow, job, step=None):
    if step:
        if step.uses:
            reason = action_reason(step.uses)
            if reason:
                return reason
        elif step.name in INFRASTRUCTURE:
            return INFRASTRUCTURE[step.name]
        if step.name not in CI_ONLY.get((workflow, job), ()):
            return None
        if step.name in CI_STEP_REASONS:
            return CI_STEP_REASONS[step.name]
        if step.name.startswith(('Pin ', 'Install Z3', 'Z3', 'Pinned solver', 'The solvers')):
            return 'CI solver provisioning is replaced by local solver selection.'
        if step.name in ('Build', 'Build Dafny', 'Build the test harness',
                         'Build resolver and language-server tests'):
            return 'Provide the built product or test assemblies before running local checks.'
        if step.name.startswith('run: ') and 'candidate.tar.gz' in step.name:
            return 'Packages or unpacks the candidate for CI job handoff.'
    if workflow == 'platform-parity.yml' or job.startswith('parity-'):
        return 'Manual platform-parity workflow with platform-specific build artifacts.'
    if workflow in ('typeencoding-a.yml', 'typeencoding-map.yml', 'operators-m1-off.yml'):
        return 'Branch-specific comparison that requires pinned historical build artifacts.'
    if job == 'binaries':
        return 'Tag or manual release packaging; boogie-provenance replays the assembly audit.'
    if workflow == DECREASES:
        return 'CI builds and hands off historical products; supply those products locally.'
    return CI_JOB_REASONS.get(job, 'Uses provisioned CI dependencies or outputs from an upstream job.')


# Two release steps wrap the same audit in different packaging scripts. Keep
# the audit invocation independently visible and check both copies below.
PROVENANCE = 'python3 .github/review/check-boogie-provenance.py'


def check_coverage(jobs):
    errors = []
    for key in sorted(jobs.keys() | LOCAL.keys() | CI_ONLY.keys()):
        label = '/'.join(key)
        if key not in jobs:
            errors.append(f'Missing inventoried job: {label}')
            continue
        job = jobs[key]
        if key not in LOCAL and key not in CI_ONLY:
            errors.append(f'Unclassified job: {label}')
        for name in set(LOCAL.get(key, ())) - job.steps.keys():
            errors.append(f'Missing local step: {label}/{name}')
        for name in set(CI_ONLY.get(key, ())) - job.steps.keys():
            errors.append(f'Missing CI-only step: {label}/{name}')
        for step in job.steps.values():
            if step.name in LOCAL.get(key, ()):
                if not step.run:
                    errors.append(f'Local step has no command: {label}/{step.name}')
            elif not exclusion(*key, step):
                errors.append(f'Unclassified step: {label}/{step.name}')
    binary_steps = jobs.get((REVIEW, 'binaries'), Job('', {}, {})).steps
    for name, directory in [('Zip', 'out/dafny'),
                            ('Cross-publish and inspect the Linux x64 archive', 'out/linux/dafny')]:
        block = binary_steps.get(name)
        if not block or f'provenance=$({PROVENANCE} {directory})' not in block.run:
            errors.append(f'Repeated Boogie provenance command differs: {name}')
    return sorted(errors)


@dataclass(frozen=True)
class Check:
    description: str
    workflow: str
    job: str
    steps: tuple


def check(description, job, *steps, workflow=REVIEW):
    return Check(description, workflow, job, steps or tuple(LOCAL[workflow, job]))


RUNTIME_VERIFY = 'Verify the Dafny sources of the runtime'
STD_VERIFY = 'Verify'
STD_EXAMPLES = 'Resolve the library\'s examples'
STD_ARCHIVES = ('Check the main and orders library binaries', 'Check target-specific library binaries')
REPORT_RU = 'Record per-program resource counts and headroom'
COMPARE_VERDICTS = 'Compare with the expected verdicts'
REGRESSIONS = 'regression-shards'
CORE_DEBUG = 'Resolution and cardinality tests with Debug contract assertions'
PIPELINE_DEBUG = 'Pipeline unit tests with Debug contract assertions'
OPTION_STEPS = (
    'Cardinality and extended-newtype lifecycle tests',
    'Literal identities are option guarded and local to each module',
    'The experimental B3 backend\'s lowering on Boogie programs (call outputs, dropped axioms, identity functions), and its option inventory',
    'Persistent task cache storage, lifecycle and option inventory',
    'Editor obligation option changes invalidate verification results',
    'Editor option changes invalidate verification results',
)

CHECKS = {
    'bookkeeping': check('Check runner policy and run the Python bookkeeping suite.', 'build',
                         *LOCAL[REVIEW, 'build'][:2]),
    'tree-controls': check('Test the tree reuse rules without consulting GitHub.', 'tree'),
    'obligation-tree-controls': check('Test the obligation tree reuse rules.', 'tree', workflow=OBLIGATION),
    'packaged-libraries': check('Smoke-test the libraries shipped in the supplied Dafny build.',
                               'build', 'Check the packaged standard libraries'),
    'runtime-verify': check('Verify the runtime Dafny sources with each library solver.',
                            'stdlib', RUNTIME_VERIFY),
    'runtime-format': check('Check the formatting of the runtime Dafny sources via the Makefile.',
                            'stdlib', RUNTIME_VERIFY),
    'stdlib': check('Verify all four library variants, check archives and resolve examples.',
                    'stdlib', STD_VERIFY, STD_EXAMPLES, *STD_ARCHIVES, REPORT_RU, COMPARE_VERDICTS),
    'suite': check('Verify the four suite shards with axioms off and on.', 'suite'),
    'verdicts': check('Run the suite and check the merged verdict baselines in both modes.', 'verdicts'),
    'axiom-resources': check('Compare local suite and library resource outputs for both axiom modes.',
                             'axiom-resources'),
    'core-debug': check('Run the resolver and cardinality tests with Debug assertions.',
                         REGRESSIONS, CORE_DEBUG),
    'pipeline-debug': check('Run the DafnyPipeline tests with Debug assertions.',
                             REGRESSIONS, PIPELINE_DEBUG),
    'option-tests': check('Run the option and option-inventory controls.', REGRESSIONS, *OPTION_STEPS),
    'regressions': check('Run the portable lit shards and the remaining shard-zero controls.', REGRESSIONS,
                         *(s for s in LOCAL[REVIEW, REGRESSIONS]
                           if s not in (CORE_DEBUG, PIPELINE_DEBUG, *OPTION_STEPS))),
    'resolver-tests': check('Run resolver and language-server recovery tests.', 'resolver-tests'),
    'resolver-matrix': check('Compare both resolver modes with the expected matrix.', 'resolver'),
    'obligation-proofs': check('Run every obligation-proof part and require one matching test each.',
                               'shard', workflow=OBLIGATION),
    'decreases-order': check('Compare default and legacy decreases orders across suite shards.',
                             'suite', workflow=DECREASES),
    'decreases-stdlib': check('Compare decreases orders across solvers and axiom modes.',
                              'std', workflow=DECREASES),
    'decreases-report': check('Summarise the local decreases-order suite and library comparisons.',
                              'report', workflow=DECREASES),
    'decreases-identity': check('Test bookkeeping and compare legacy translation with the pre-fix build.',
                                'build', workflow=DECREASES),
    'boogie-provenance': check('Match the published Boogie assembly to the checksum-pinned package.',
                               'binaries', 'Zip'),
    'statement-conclusions': check('Run fixtures with statement-expression conclusions off and on.',
                                   'statement-conclusions'),
    'integer-bitwise-reference': check('Check reference proofs and false controls with both solvers and resolvers.',
                                       'integer-bitwise-reference'),
    'finite-support': check('Check packaged translation and the finite-support boundary.',
                            'finite-support'),
    'verification-batch': check('Exercise fresh verification requests and cold input invalidation.',
                                'verification-batch'),
    'javascript-runtime': check('Run bitwise runtime identity, boundary and differential tests.',
                                'javascript-runtime'),
    'termination-census': check('Count unchecked termination premises in suite and library sources.',
                                'census', workflow='issue211-census.yml'),
    'termination-stdlib': check('Build and test the modular termination core and checked catalog.',
                                'core', workflow='issue211-std.yml'),
    'pipeline-profile': check('Run the pipeline profile with the PR workflow defaults.',
                              'profile', workflow='issue241-pipeline-profile.yml'),
}


def matrix(job, key):
    match = re.search(rf'(?m)^    {key}: (\[.*\])$', job.fields)
    if not match:
        raise ValueError(f'Expected an inline {key} matrix')
    return [scalar(value) for value in match[1][1:-1].split(',')]


def substitute(body, values):
    for key, value in values.items():
        body = body.replace('${{ ' + key + ' }}', value)
    if '${{' in body:
        raise ValueError(f'Unresolved Actions expression in:\n{body}')
    return body


def replace(body, old, new):
    if old not in body:
        raise ValueError(f'Workflow command no longer contains {old!r}')
    return body.replace(old, new)


def list_checks(jobs):
    for name, spec in CHECKS.items():
        where = f'{spec.workflow}/{spec.job}'
        steps = '; '.join(spec.steps)
        if name == 'verdicts':
            steps = 'suite: Verify and record resources; verdicts: ' + steps
        elif name == 'runtime-format':
            steps = 'Makefile: check-format (companion to ' + steps + ')'
        elif name == 'boogie-provenance':
            steps += '; Cross-publish and inspect the Linux x64 archive (assembly audit only)'
        print(f'{name} | local | {where} | {steps} | {spec.description}')
    for key, job in jobs.items():
        if key not in LOCAL:
            print(f'{key[1]} | CI only | {"/".join(key)} | {exclusion(*key)}')
    # Group repeated infrastructure steps but retain the exact job and step.
    reasons = {}
    for key, job in jobs.items():
        for step in job.steps.values():
            if step.name in LOCAL.get(key, ()):
                continue
            reason = exclusion(*key, step)
            reasons.setdefault((step.name, reason), []).append('/'.join(key))
    for (step, reason), locations in reasons.items():
        print(f'{step} | CI only | {", ".join(locations)} | {reason}')
    print('Zip (packaging and catalog audit) | CI only | review.yml/binaries | '
          'Requires the self-contained release layout and built catalog reader.')
    print('maintenance | CI only | maintenance.yml | Scheduled/dispatch release tags and scratch cleanup.')
    print('test-generation | absent | No pull-request workflow runs DafnyTestGeneration tests.')


def quote(path):
    return shlex.quote(str(path))


class Replay:
    def __init__(self, jobs, args):
        self.jobs = jobs
        self.out = args.out.resolve()
        self.dll = args.dafny.resolve()
        self.launcher = self.out / 'tool' / 'Dafny'
        self.overrides = args.solvers
        self.archives = args.archives
        self.harness = re.search(r'DefaultZ3Version = "([^"]+)"',
                                 (ROOT / 'Source/DafnyCore/DafnyOptions.cs').read_text())[1]

    def solver(self, version):
        path = self.out / 'solvers' / version / 'path'
        if version in self.overrides:
            return quote(self.overrides[version]), self.archives.get(version)
        return f'"$(cat {quote(path)})"', path.with_name('archive.zip')

    def solver_setup(self, version):
        if version in self.overrides:
            return None
        directory = self.out / 'solvers' / version
        dest = quote(directory)
        # Cache inside this out directory only after successful checksum verification.
        return (f'mkdir -p {dest}\n'
                f'if ! test -s {dest}/path || ! test -x "$(cat {dest}/path)"; then\n'
                f'  solver=$(sh .github/review/setup-z3.sh {quote(version)} {dest})\n'
                f'  printf "%s\\n" "$solver" > {dest}/path\nfi')

    def context(self, directory, version=None, launcher=False):
        text = []
        if directory != ROOT:
            text.append(f'mkdir -p {quote(directory)}')
            for name in ('.github', 'Source', 'Scripts'):
                link, source = quote(directory / name), quote(ROOT / name)
                text.append(f'if ! test -e {link} && ! test -L {link}; then ln -s {source} {link}; fi')
                text.append(f'test {link} -ef {source}')
        if launcher:
            wrapper = '#!/bin/sh\nexec dotnet ' + quote(self.dll) + ' "$@"\n'
            text.extend([f'mkdir -p {quote(self.launcher.parent)}',
                         f'printf %s {quote(wrapper)} > {quote(self.launcher)}',
                         f'chmod +x {quote(self.launcher)}'])
        if version:
            setup = self.solver_setup(version)
            if setup:
                text.append(setup)
        return '\n'.join(text)

    def stage_harness(self, versions):
        commands = ['mkdir -p Binaries/z3/bin']
        for version in dict.fromkeys(versions):
            if setup := self.solver_setup(version):
                commands.append(setup)
            solver, _ = self.solver(version)
            dest = f'Binaries/z3/bin/z3-{version}'
            commands.append(f'if test -e {dest} || test -L {dest}; then\n'
                            f'  cmp {solver} {dest}\n'
                            f'else\n  cp {solver} {dest}\nfi')
        return '\n'.join(commands)

    def workflow_step(self, spec, name):
        return self.jobs[spec.workflow, spec.job].steps[name]

    def render(self, spec, name, directory, version=None, values=None):
        step = self.workflow_step(spec, name)
        values = dict(values or {})
        values.setdefault('needs.build.outputs.version', 'local')
        # Each command runs in its own shell. Export the local equivalents of
        # the Actions inputs, setup-step outputs and summary file it consumes.
        env = {'PROBE': 'false', 'GITHUB_STEP_SUMMARY': str(directory / 'summary.md')}
        job_env = self.jobs[spec.workflow, spec.job].env
        ci_env = {key: value for key, value in job_env.items()
                  if not key.startswith(('Z3_', 'HARNESS_Z3_')) or f'${key}' in step.run}
        ci_env.update(env_block(step.fields))
        for key, value in ci_env.items():
            fallback = re.fullmatch(r"\$\{\{ inputs\.\w+ \|\| '([^']*)' \}\}", value)
            if fallback:
                env[key] = fallback[1]
            elif value.startswith('${{ inputs.'):
                env[key] = 'false'
            elif not value.startswith('${{ github.workspace'):
                env[key] = scalar(substitute(value, values))
        body = step.run
        if version:
            solver, archive = self.solver(version)
            values['steps.z3.outputs.path'] = '"$Z3"'
            env['Z3V'] = version
        else:
            archive = None
        body = body.replace("'${{ steps.z3.outputs.path }}'", '${{ steps.z3.outputs.path }}')
        body = substitute(body, values)
        for token in ('$PWD/out/dafny/Dafny.dll', '$PWD/out/dafny/Dafny',
                      'out/dafny/Dafny', 'out/candidate/Dafny'):
            # Some callers already quote the workflow argument.
            target = self.dll if token.endswith('.dll') else self.launcher
            body = re.sub(r'(?<![\w/])(?:"' + re.escape(token) + r'"|' +
                          re.escape(token) + r')(?![\w./])', lambda _: quote(target), body)
        if '--archive ci-z3/archive.zip' in body:
            body = body.replace(' --archive ci-z3/archive.zip', f' --archive {quote(archive)}' if archive else '')
        if 'VERIFY_OPTIONS=' in body:
            # make expands variable values as shell source in its recipe.
            body = body.replace('DAFNY=' + quote(self.launcher),
                                'DAFNY=' + quote(quote(self.launcher)))
            body = body.replace('--solver-path $Z3 ', '--solver-path $Z3_FOR_MAKE ')
        prefix = [f'export {key}={quote(value)}' for key, value in env.items()]
        if version:
            prefix.extend([f'Z3={solver}', 'export Z3'])
        if 'VERIFY_OPTIONS=' in body:
            prefix.append('printf -v Z3_FOR_MAKE "%q" "$Z3"')
        return '\n'.join([*prefix, body])

    def suite(self):
        spec = CHECKS['suite']
        matrix_job = self.jobs[REVIEW, 'suite']
        for axioms, shard in product(matrix(matrix_job, 'axioms'), matrix(matrix_job, 'shard')):
            directory = self.out / 'measurements' / f'verdicts-{axioms}-{shard}'
            yield self.variant(spec, directory, '5.1.0', launcher=True,
                               values={'matrix.axioms': axioms, 'matrix.shard': shard,
                                       "matrix.axioms == 'on'": str(axioms == 'on').lower()})

    def variant(self, spec, directory, version=None, launcher=False, values=None, steps=None,
                workspace=True):
        names = spec.steps if steps is None else steps
        group = []
        if workspace:
            setup = self.context(directory, version, launcher)
        else:
            setup = f'mkdir -p {quote(directory)}'
        if setup:
            group.append((ROOT, setup, False))
        for name in names:
            step = self.workflow_step(spec, name)
            body = self.render(spec, name, directory, version, values)
            group.append((directory if workspace else ROOT, body, field(step.fields, 'if') == 'always()'))
        return group

    def library(self, spec):
        job = self.jobs[REVIEW, 'stdlib']
        for solver, axioms in product(matrix(job, 'z3'), matrix(job, 'axioms')):
            version = self.harness if solver == 'of the tests' else solver
            directory = self.out / 'measurements' / f'std-verdicts-{axioms}-z3-{version}'
            steps = []
            for name in spec.steps:
                condition = field(self.workflow_step(spec, name).fields, 'if')
                if condition == "matrix.z3 == '5.1.0' && matrix.axioms == 'off'":
                    if solver != '5.1.0' or axioms != 'off':
                        continue
                elif condition == "matrix.axioms == 'off'":
                    if axioms != 'off':
                        continue
                elif condition not in ('', 'always()'):
                    raise ValueError(f'Unsupported standard-library step condition: {condition}')
                steps.append(name)
            if steps:
                yield self.variant(spec, directory, version, launcher=True, steps=steps,
                                   values={'matrix.axioms': axioms,
                                           "matrix.axioms == 'on'": str(axioms == 'on').lower()})

    def merge_verdicts(self, spec):
        shards = matrix(self.jobs[REVIEW, 'suite'], 'shard')
        for axioms in matrix(self.jobs[REVIEW, 'verdicts'], 'axioms'):
            dest = self.out / 'verdicts' / axioms
            links = []
            for shard in shards:
                base = f'verdicts-{axioms}-{shard}'
                links.append(f'ln -sf {quote(self.out / "measurements" / base / (base + ".tsv"))} '
                             f'{quote(dest / (base + ".tsv"))}')
            plan = self.out / 'measurements' / f'verdicts-{axioms}-{shards[0]}' / 'plan.tsv'
            links.append(f'ln -sf {quote(plan)} {quote(dest / "plan.tsv")}')
            group = self.variant(spec, dest, values={'matrix.axioms': axioms})
            group.insert(1, (ROOT, '\n'.join(links), False))
            yield group

    def harness_checks(self, name, spec):
        if name == 'obligation-proofs':
            solver_step = self.jobs[OBLIGATION, 'shard'].steps['Z3 5.1.0']
            pinned = re.search(r'Binaries/z3/bin/z3-(\d+\.\d+\.\d+)', solver_step.run)
            if not pinned:
                raise ValueError('Expected pinned obligation-proof harness solver')
            setup = self.stage_harness([pinned[1]])
            for part in matrix(self.jobs[OBLIGATION, 'shard'], 'part'):
                directory = self.out / name / part
                step = spec.steps[0]
                body = self.render(spec, step, directory, values={'matrix.part': part})
                body = replace(body, 'test.log', quote(directory / 'test.log'))
                yield [(ROOT, f'mkdir -p {quote(directory)}\n{setup}', False), (ROOT, body, False)]
            return
        version = '5.1.0'
        setup = None
        uses_solver = name in ('regressions', 'option-tests', 'resolver-tests')
        if name in ('regressions', 'option-tests'):
            solver_step = self.jobs[REVIEW, REGRESSIONS].steps['The solvers the tests expect']
            pins = re.search(r'for version in "\$v" ((?:[\d.]+ ?)+); do', solver_step.run)
            if not pins:
                raise ValueError('Expected CI harness solver versions')
            setup = self.stage_harness([self.harness, *pins[1].split()])
        elif name == 'resolver-tests':
            setup = self.solver_setup(version)
        directory = self.out / name
        group = [(ROOT, f'mkdir -p {quote(directory)}' + ('\n' + setup if setup else ''), False)]
        for step in spec.steps:
            condition = field(self.workflow_step(spec, step).fields, 'if')
            if condition not in ('', 'matrix.shard == 0'):
                raise ValueError(f'Unsupported harness step condition: {condition}')
            shards = (matrix(self.jobs[REVIEW, REGRESSIONS], 'shard')
                      if step == 'Run the tests named in .github/review/regressions.d/' else ['0'])
            for shard in shards:
                body = self.render(spec, step, directory, version if uses_solver else None,
                                   values={'matrix.shard': shard})
                replacements = {
                    'Persistent IDE cache native evidence and lifecycle': {
                        '$(sh .github/review/setup-z3.sh 5.1.0 "$TMPDIR/ide-cache-z3")': '"$Z3"'},
                    'Reverified replacements preserve exact client Boogie and SMT': {
                        'Binaries/z3/bin/z3-5.1.0 source-contracts-substitution':
                        '"$Z3" ' + quote(directory / 'source-contracts-substitution')},
                    'The checked B3 snapshot that the worker runs verifies': {
                        'b3-bootstrap.log': quote(directory / 'b3-bootstrap.log')},
                }
                for old, new in replacements.get(step, {}).items():
                    body = replace(body, old, new)
                group.append((ROOT, body, False))
        yield group

    def decreases(self, name, spec):
        directory = self.out / 'decreases-order'
        version = '5.1.0'
        if name == 'decreases-report':
            group = self.variant(spec, directory)
            cwd, body, always = group[-1]
            group[-1] = (cwd, replace(body, '--input measurements', '--input results'), always)
            yield group
        elif name == 'decreases-order':
            for axioms in matrix(self.jobs[DECREASES, 'suite'], 'axioms'):
                group = self.variant(spec, directory, version, launcher=True,
                                     values={'matrix.axioms': axioms})
                cwd, body, always = group[-1]
                group[-1] = (cwd, replace(body, '"$Z3_ARCHIVE/bin/z3"', '"$Z3"'), always)
                yield group
        elif name == 'decreases-stdlib':
            group = self.variant(spec, directory, version, launcher=True)
            setup = self.solver_setup('4.12.1')
            if setup:
                group.insert(1, (ROOT, setup, False))
            cwd, body, always = group[-1]
            for old, new in [
                ('"$PWD/$Z3_ARCHIVE/bin/z3"', '"$Z3"'),
                ('"$PWD/z3h/z3-4.12.1"', self.solver('4.12.1')[0]),
            ]:
                body = replace(body, old, new)
            group[-1] = (cwd, body, always)
            yield group
        else:
            group = self.variant(spec, directory, version, launcher=True)
            cwd, body, always = group[-1]
            for old, new in [
                ('out/baseline/Dafny', '"${DAFNY_BASELINE:?Set DAFNY_BASELINE to the pre-fix Dafny executable}"'),
                ('"$Z3_ARCHIVE/bin/z3"', '"$Z3"'),
                ('exit 0', 'exit "$result"'),
            ]:
                body = replace(body, old, new)
            group[-1] = (cwd, body, always)
            yield group

    def plan(self, name):
        spec = CHECKS[name]
        if name == 'suite':
            yield from self.suite()
        elif name == 'verdicts':
            yield from self.merge_verdicts(spec)
        elif name == 'stdlib':
            yield from self.library(spec)
        elif name == 'integer-bitwise-reference':
            job = self.jobs[REVIEW, spec.job]
            for solver, resolver in product(matrix(job, 'z3'), matrix(job, 'resolver')):
                version = self.harness if solver == 'of the tests' else solver
                yield self.variant(spec, self.out / name / f'{version}-{resolver}', version,
                                   launcher=True, values={'matrix.resolver': resolver})
        elif name in ('core-debug', 'pipeline-debug', 'option-tests', 'regressions',
                      'obligation-proofs', 'resolver-tests'):
            yield from self.harness_checks(name, spec)
        elif name.startswith('decreases-'):
            yield from self.decreases(name, spec)
        elif name == 'runtime-verify':
            yield from self.library(spec)
        elif name == 'runtime-format':
            body = self.workflow_step(spec, RUNTIME_VERIFY).run
            make, directory_flag, directory, target, *_ = shlex.split(body)
            if (make, directory_flag, target) != ('make', '-C', 'verify'):
                raise ValueError('Expected a direct runtime make verify command')
            if not re.search(r'^check-format:', (ROOT / directory / 'Makefile').read_text(), re.M):
                raise ValueError('Runtime Makefile has no check-format target')
            setup = self.context(ROOT, launcher=True)
            command = shlex.join([make, directory_flag, directory, 'check-format',
                                  'DAFNY=' + quote(self.launcher)])
            yield [(ROOT, setup, False), (ROOT, command, False)]
        elif name == 'boogie-provenance':
            yield [(ROOT, f'{PROVENANCE} {quote(self.dll.parent)}', False)]
        else:
            version = {'packaged-libraries': self.harness, 'finite-support': '5.1.0',
                       'statement-conclusions': '5.1.0', 'verification-batch': '5.1.0',
                       'pipeline-profile': '5.1.0', 'termination-stdlib': '5.1.0'}.get(name)
            directory = self.out if name == 'axiom-resources' else self.out / name
            launcher = name not in ('bookkeeping', 'tree-controls', 'obligation-tree-controls',
                                    'axiom-resources', 'javascript-runtime', 'termination-census')
            workspace = name not in ('bookkeeping', 'tree-controls', 'obligation-tree-controls',
                                     'javascript-runtime')
            group = self.variant(spec, directory, version, launcher=launcher, workspace=workspace)
            if name == 'packaged-libraries':
                cwd, body, always = group[-1]
                group[-1] = (cwd, replace(body, '$(sh .github/review/setup-z3.sh "$v" z3h)', '"$Z3"'), always)
            yield group


def execute(group, dry_run):
    failed = False
    for directory, body, always in group:
        if failed and not always:
            continue
        argv = ['bash', '--noprofile', '--norc', '-eo', 'pipefail', '-c', body]
        print(f'(cd {quote(directory)} && {shlex.join(argv)})', flush=True)
        if not dry_run:
            try:
                result = subprocess.run(argv, cwd=directory).returncode
            except OSError as error:
                print(error, file=sys.stderr)
                result = 127
            print(f'exit {result}', flush=True)
            failed |= result != 0
    return not failed


def by_version(values):
    result = {}
    for value in values:
        version, separator, path = value.partition('=')
        if not separator:
            version, path = '5.1.0', value
        if not re.fullmatch(r'\d+\.\d+\.\d+', version) or not path:
            raise ValueError(f'Expected PATH or VERSION=PATH: {value}')
        if version in result:
            raise ValueError(f'Duplicate path for Z3 {version}')
        result[version] = Path(path).resolve()
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('list', help='list local and CI-only checks')
    run = commands.add_parser('run', help='run the named checks in order')
    run.add_argument('names', nargs='+', choices=sorted(CHECKS))
    run.add_argument('--dafny', type=Path, default=ROOT / 'out/dafny/Dafny.dll')
    run.add_argument('--z3', action='append', default=[], metavar='[VERSION=]PATH')
    run.add_argument('--z3-archive', action='append', default=[], metavar='[VERSION=]PATH')
    run.add_argument('--out', type=Path, default=ROOT / 'out/local-checks')
    run.add_argument('--dry-run', action='store_true')
    args = parser.parse_args(argv)
    try:
        jobs = inventory(load_sources())
        if errors := check_coverage(jobs):
            raise ValueError('\n'.join(errors))
        if args.command == 'list':
            list_checks(jobs)
            return 0
        args.solvers = by_version(args.z3)
        args.archives = by_version(args.z3_archive)
        if args.archives.keys() - args.solvers.keys():
            raise ValueError('--z3-archive requires a matching --z3 override')
        replay = Replay(jobs, args)
        # Resolve every requested command before starting any work.
        names = list(dict.fromkeys(args.names))
        plans = {name: list(replay.plan(name)) for name in names}
        if 'verdicts' in plans and 'suite' not in plans:
            plans['suite'] = list(replay.plan('suite'))
    except (OSError, ValueError, KeyError) as error:
        print(error, file=sys.stderr)
        return 1

    def run_plan(name):
        # Evaluate all variants, even if an earlier matrix entry fails.
        statuses = [execute(group, args.dry_run) for group in plans[name]]
        return all(statuses)

    results = {}
    for name in names:
        if name == 'verdicts' and 'suite' not in results:
            results['suite'] = run_plan('suite')
        if name == 'verdicts' and not results['suite']:
            print('Cannot compare verdicts after a failed suite run.', file=sys.stderr)
            results[name] = False
        elif name not in results:
            results[name] = run_plan(name)
    return 0 if all(results.values()) else 1


if __name__ == '__main__':
    sys.exit(main())
