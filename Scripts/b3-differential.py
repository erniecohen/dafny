#!/usr/bin/env python3
"""Compare native and B3 verification across the fork's differential corpus."""

import argparse
import concurrent.futures
from copy import copy
from fnmatch import fnmatchcase
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys
import tempfile
from threading import Event

SPEC = importlib.util.spec_from_file_location('b3_acceptance', Path(__file__).with_name('b3-acceptance.py'))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)
ROOT = Path(acceptance.ROOT)
DRIVER = ROOT / 'Binaries/net10.0/Dafny.dll'
WORKER = ROOT / 'Source/DafnyB3.Worker/bin/Release/net10.0/DafnyB3.Worker.dll'
LEDGER = ROOT / 'docs/dev/b3/acceptance/differences.json'
DEADLINES = ROOT / 'docs/dev/b3/acceptance/deadlines.json'
LIT = ROOT / 'Source/IntegrationTests/TestFiles/LitTests/LitTest'
STD = ROOT / 'Source/DafnyStandardLibraries/src/Std'
TARGETS = ('notarget', 'cs', 'java', 'js', 'go', 'py')
AGREE_PROVED = 'agree-proved'
AGREE_FAILED = 'agree-failed'
UNSUPPORTED = 'B3-unsupported'
INCONCLUSIVE = 'B3-inconclusive'
LOST = 'B3 lost a proof'
ONLY = 'B3-only success'
CLASSES = (ONLY, AGREE_PROVED, AGREE_FAILED, UNSUPPORTED, INCONCLUSIVE, LOST)
DIFFERENCES = (UNSUPPORTED, INCONCLUSIVE, LOST, ONLY)
ISSUE_URL = r'https://github\.com/erniecohen/dafny/issues/[1-9][0-9]*'
TOOL_ERROR = 'B3 reported a tool error or cancellation'
TOOL_ERROR_DETAIL = 'B3: ToolError'
DEADLINE_ERROR = 'the outer process deadline interrupted verification'
# A reviewed invocation that B3 cannot finish within the default process cap.
DEADLINE_SECONDS = 900
DEADLINE_REASON = f'B3 exceeds {DEADLINE_SECONDS} s'
GROUPS = ('lit', 'soundness', 'stdlib', 'b3', 'acceptance')
DEFAULTS = ['--allow-warnings', '--cores:2', '--verification-time-limit:120']
LIT_DEFAULTS = [
    '--type-system-refresh', '--general-traits=datatype', '--general-newtypes',
    '--use-basename-for-filename', '--show-snippets:false', '--standard-libraries:false',
    '--resource-limit:50e6', '--verification-time-limit:300',
]
WRAPPER_DEFAULTS = LIT_DEFAULTS + ['--allow-axioms']
LEGACY_RESOLVER = ['--type-system-refresh=false', '--general-traits=legacy', '--general-newtypes=false']
RUN = re.compile(r'^\s*//\s*RUN:\s*(.+)$')
# Pure compilation and evidence output switches. Keep options that change checking,
# including native-only options, so B3's capability rejection is visible.
OUTPUT_VALUE = {
    '-t', '--target', '--output', '--main-method', '--log-format', '--pipeline-profile',
    '--coverage-report', '--build-path', '--input-path', '--translation-record',
    '--build', '-b', '--test-assumptions',
}
OUTPUT_FLAG = {
    '--compile-verbose', '--spill-translation', '--optimize-erasable-datatype-wrapper',
    '--add-compile-suffix', '--compile-suffix', '--json-diagnostics', '--json-output',
    '--include-runtime', '--include-test-runner', '--translate-standard-library',
}
OWNED_VALUE = {
    '--verification-backend', '--b3-worker', '--b3-solver', '--solver-path', '--cores',
}
PATH_VALUE = {
    '--library', '--filter-position', '--filter-position-batch', '--prelude',
    '--bprint', '--dprint', '--pprint', '--print', '--rprint', '--sprint', '--solver-log',
}
# Options whose value is a file that verification reads.
READ_PATH_VALUE = {'--library', '--prelude'}
SOURCE_SUFFIXES = ('.dfy', '.toml', '.doo', '.dfyi')
COMPILER_INPUT_SUFFIXES = ('.cs', '.dll', '.go', '.h', '.jar', '.java', '.js', '.mjs', '.py', '.rs')
# Review.md identifies the repaired cases. Include legacy comparison variants
# as separate invocations when their RUN lines explicitly select them.
REPAIRED = {
    23, 39, 48, 74, 82, 100, 106, 107, 113, 132, 147, 148, 166, 193, 246, 264, 284,
    325, 339, 404, 405, 408, 409, 410, 411, 412, 445, 453, 457, 471, 472, 479, 481,
    483, 491, 495, 516,
    6366, 6531, 6532, 6533, 6534, 6535, 6536, 6537, 1168,
}


def repo_path(path):
    return path.relative_to(ROOT).as_posix()


def legacy_verify_args(args):
    """Translate the verification part of a legacy command when its options have a modern equivalent."""
    value_options = {'functionSyntax': '--function-syntax', 'timeLimit': '--verification-time-limit',
                     'rlimit': '--resource-limit', 'typeSystemRefresh': '--type-system-refresh',
                     'generalNewtypes': '--general-newtypes'}
    output_options = {'compile', 'compileTarget', 'optimize', 'coverage', 'spillTargetCode', 'out',
                      'useRuntimeLib', 'runAllTests', 'verificationLogger', 'diagnosticsFormat',
                      'print', 'dprint', 'rprint', 'printTooltips', 'tracePOs', 'showSnippets',
                      'useBaseNameForFileName', 'useBasenameForFilename', 'xml', 'vcsCores'}
    result = []
    skip_value = False
    for arg in args:
        if arg in ('>', '>>', '&>', '&>>', '|', '&&', '||', ';'):
            break
        if skip_value:
            skip_value = False
            continue
        if arg == '--no-verify' or arg.lstrip('/-') in ('noVerify', 'dafnyVerify:0', 'help', 'version'):
            return None
        if not arg.startswith(('/', '-')):
            if arg == '%s' or arg.endswith(SOURCE_SUFFIXES):
                result.append(arg)
            continue  # external compiler input
        name, _, value = arg.lstrip('/-').partition(':')
        if name in output_options:
            skip_value = name == 'compileTarget' and not value
        elif name in value_options and value:
            if name in ('typeSystemRefresh', 'generalNewtypes'):
                if value not in ('0', '1'):
                    raise ValueError(f'legacy option {name} requires a boolean')
                value = {'0': 'false', '1': 'true'}[value]
            result.append(f'{value_options[name]}={value}')
        elif name in ('restartProver', 'proverOpt', 'typeEncoding', 'proverWarnings'):
            result.append(f'--boogie=/{name}' + (f':{value}' if value else ''))
        elif name == 'autoTriggers' and value in ('0', '1'):
            result.append('--manual-triggers=' + ('true' if value == '0' else 'false'))
        elif name == 'deprecation' and value == '0':
            result.append('--allow-deprecation')
        elif name in ('noNLarith', 'verifyAllModules', 'warnContradictoryAssumptions', 'warnRedundantAssumptions'):
            result.append({'noNLarith': '--disable-nonlinear-arithmetic', 'verifyAllModules': '--verify-included-files',
                           'warnContradictoryAssumptions': '--warn-contradictory-assumptions',
                           'warnRedundantAssumptions': '--warn-redundant-assumptions'}[name])
        else:
            raise ValueError(f'legacy option {name} requires a modern verification equivalent')
    return result


def run_tokens(line):
    # A descriptor redirection such as `2>` would lex as an argument `2`
    # followed by `>`. Drop the descriptor; a separated `2 >` stays an argument.
    line = re.sub(r'(^|\s)\d+(?=[<>])', r'\1', line)
    lexer = shlex.shlex(line, posix=True, punctuation_chars='<>|&;')
    lexer.whitespace_split = True
    lexer.commenters = ''
    return list(lexer)


def generated_outputs(path, line):
    """The files that a lit RUN line writes for later lines: an --output or -o path, and the library
    that `build -t:lib` writes beside each Dafny source when no output is named."""
    tokens = run_tokens(line)
    cwd = ROOT if '%baredafnyAtRepositoryRoot' in tokens else path.parent

    def resolve(value):
        value = value.replace('%S', str(path.parent)).replace('%s', str(path))
        return (cwd / value).resolve() if value and '%' not in value else None

    outputs = set()
    named = False
    for pos, arg in enumerate(tokens):
        name, sep, value = arg.partition('=')
        if name in ('--output', '-o'):
            named = True
            if output := resolve(value if sep else ''.join(tokens[pos + 1:pos + 2])):
                outputs.add(output)
    library = any(re.fullmatch(r'(?:-t|--target)[:=]lib', arg) or (arg in ('-t', '--target') and nxt == 'lib')
                  for arg, nxt in zip(tokens, tokens[1:] + ['']))
    building = '%build' in tokens or any(command in ('%baredafny', '%baredafnyAtRepositoryRoot') and arg == 'build'
                                         for command, arg in zip(tokens, tokens[1:]))
    if building and library and not named:
        outputs |= {output.with_suffix('.doo') for arg in tokens if arg.endswith('.dfy')
                    if (output := resolve(arg)) is not None}
    return outputs


def generated_by(source, outputs):
    """The earlier output that `source` is: that path, or, for a library, that path with `.doo` added."""
    return next((output for output in sorted(outputs) if source == output
                 or (source.suffix == '.doo' and source.with_suffix('') == output)), None)


def lit_variants(path, line, generated=frozenset()):
    """Extract a direct Dafny verification from a lit RUN line without executing shell.

    `generated` holds the outputs of the file's earlier RUN lines. A verification that reads one needs a
    fixture that the runner does not replay, so it is excluded with that reason.
    """
    tokens = run_tokens(line)
    expected_exit = None
    if tokens[:1] == ['%exits-with']:
        expected_exit = int(tokens[1]) if tokens[1:2] and tokens[1].isdigit() else None
        tokens = tokens[2:]
    if tokens[:1] == ['!']:
        tokens = tokens[1:]
    if not tokens:
        return []
    command, *args = tokens
    cwd = ROOT if command == '%baredafnyAtRepositoryRoot' else path.parent
    defaults = LIT_DEFAULTS
    modes = [[]]
    if command in ('%baredafny', '%baredafnyAtRepositoryRoot', '%dafny'):
        if not args or args[0] not in ('verify', 'build', 'run', 'test', 'translate'):
            if command == '%dafny' or any(re.match(r'^/compile(?::[0-4])?$', arg) for arg in args):
                args = legacy_verify_args(args)
                if args is None:
                    return []
                command = '%verify'
                defaults = WRAPPER_DEFAULTS
                modes = [LEGACY_RESOLVER]
            else:
                return []
        else:
            command = '%' + args.pop(0)
            defaults = []
    if command in ('%testDafnyForEachCompiler', '%testDafnyForEachResolver'):
        head = args[:args.index('--')] if '--' in args else args
        extra = args[len(head) + 1:]
        modes = [LEGACY_RESOLVER]
        if command == '%testDafnyForEachResolver' or any(arg.startswith('--refresh-exit-code') for arg in head):
            modes.append([])
        defaults = WRAPPER_DEFAULTS
        sources = [arg for arg in head if arg == '%s' or arg.endswith('.dfy')]
        if len(sources) != 1:
            raise ValueError('resolver or compiler wrapper needs a single Dafny test file')
        args = sources + extra
    elif command == '%translate':
        # The target is positional for translate.
        args = args[1:]
        defaults = []
    elif command not in ('%verify', '%verify-process', '%build', '%run', '%test'):
        if '%verify' in tokens or '%verify-process' in tokens:
            raise ValueError('verification requires lit shell setup')
        return []

    clean = []
    inputs = []
    skip = False
    run_input = False
    compiling = command in ('%build', '%run', '%test', '%translate')
    for pos, arg in enumerate(args):
        if arg in ('>', '>>', '&>', '&>>', '|', '&&', '||', ';', '--', '2>&1'):
            break
        if arg in ('<', '<<'):
            raise ValueError('verification reads redirected input')
        if skip:
            skip = False
            continue
        name = acceptance.option_name(arg)
        if name == '--input' and command == '%run':
            if arg == name:
                run_input = True
                continue
            arg = arg[len(name) + 1:]
            run_input = True
        if run_input:
            run_input = False
            if not arg.endswith(SOURCE_SUFFIXES) and arg != '%s':
                continue
        if name in OWNED_VALUE | OUTPUT_VALUE:
            skip = arg == name
        elif name in OUTPUT_FLAG:
            skip = arg == name and args[pos + 1:pos + 2] in (['true'], ['false'])
        elif name == '--no-verify':
            if arg not in ('--no-verify=false', '--no-verify:false') and args[pos + 1:pos + 2] != ['false']:
                return []
            skip = arg == name
        elif arg in ('%args', '%trargs'):
            clean += WRAPPER_DEFAULTS if arg == '%args' else LIT_DEFAULTS
        else:
            arg = arg.replace('%repositoryRoot', str(ROOT)).replace('%S', str(path.parent))
            arg = arg.replace('%s', str(path))
            if compiling and not arg.startswith('-') and arg.endswith(COMPILER_INPUT_SUFFIXES):
                continue
            if re.search(r'%(?!t(?=[0-9./_-]|$))[A-Za-z]', arg):
                raise ValueError('verification needs another lit substitution')
            if (not arg.startswith('-') and '%t' not in arg
                    and (arg.endswith(SOURCE_SUFFIXES) or (clean and clean[-1] in READ_PATH_VALUE))):
                source = (cwd / arg).resolve()
                if generated_by(source, generated):
                    raise ValueError('verification needs a fixture that an earlier RUN line generates: '
                                     + (repo_path(source) if source.is_relative_to(ROOT) else source.name))
            if (arg.endswith(SOURCE_SUFFIXES) and not arg.startswith('-')
                    and '%t' not in arg and (not clean or clean[-1] not in PATH_VALUE)):
                source = (cwd / arg).resolve()
                if not source.is_relative_to(ROOT):
                    raise ValueError('verification input is outside the checkout')
                inputs.append(repo_path(source))
                continue
            if '%t' in arg:
                # Allow native output options to be tested, but do not run a
                # verifier that would read a prerequisite lit output.
                prior = acceptance.option_name(clean[-1]) if clean else ''
                outputs = {'--bprint', '--pprint', '--sprint', '--print', '--rprint', '--boogie',
                           '--solver-log', '--verification-coverage-report', '--cache-dir'}
                if name not in outputs and not (name == arg and prior in outputs):
                    raise ValueError('verification consumes a generated lit input')
            clean.append(arg)
    if not inputs:
        raise ValueError('verification has no directly addressable Dafny input')

    result = []
    for mode in modes:
        options = acceptance.merge_options(DEFAULTS, defaults)
        options = acceptance.merge_options(options, mode)
        options = acceptance.merge_options(options, clean)
        # Default arguments may set this already. An explicit value in a RUN
        # line is stripped above, as the scheduling limit is corpus-wide.
        variant = {'inputs': inputs, 'options': options, 'cwd': str(cwd)}
        if expected_exit == 1:
            # The test expects Dafny to reject the command line; see classify.
            variant['expected_exit'] = expected_exit
        result.append(variant)
    return result


def file_variants(path, text):
    """The distinct verification invocations of a lit file's RUN lines, its groups, and its exclusions."""
    variants = []
    groups = {'lit'}
    exclusions = []
    generated = set()
    for number, line in enumerate(text.splitlines(), 1):
        match = RUN.match(line)
        if not match:
            continue
        if re.search(r'--verification-backend[ =:]b3\b', match[1]) or '--b3-worker' in match[1]:
            groups.add('b3')
        try:
            for variant in lit_variants(path, match[1], frozenset(generated)):
                options = variant['options']
                read = [options[i + 1] for i, option in enumerate(options[:-1]) if option in READ_PATH_VALUE]
                missing = [name for name in variant['inputs'] if not (ROOT / name).is_file()]
                missing += [repo_path(file) if file.is_relative_to(ROOT) else name for name in read
                            if not (file := (Path(variant['cwd']) / name).resolve()).is_file()]
                if missing:
                    raise ValueError('verification input is missing: ' + ', '.join(missing))
                if variant not in variants:
                    variants.append(variant)
        except ValueError as error:
            exclusions.append({'path': repo_path(path), 'line': number, 'reason': str(error)})
        generated |= generated_outputs(path, match[1])
    return variants, groups, exclusions


def corpus():
    programs = {}
    exclusions = []
    for path in sorted(LIT.rglob('*.dfy')):
        variants, groups, excluded = file_variants(path, path.read_text(encoding='utf-8-sig', errors='replace'))
        exclusions += excluded
        if not variants:
            continue
        issue = re.match(r'(?:git(?:hub)?|boogie)-issue-?(\d+)', path.name)
        if path.parent.name == 'git-issues' and issue and int(issue[1]) in REPAIRED:
            groups.add('soundness')
        name = repo_path(path)
        programs[name] = {'id': name, 'path': name, 'groups': sorted(groups), 'variants': variants}

    focused = acceptance.load_corpus(ROOT / acceptance.CORPUS)
    for entry in focused['cases']:
        name = entry['path']
        if name in programs:
            programs[name]['groups'].append('acceptance')
            continue
        options = acceptance.merge_options(focused['default_options'], entry['options'])
        options = acceptance.merge_options(options, ['--cores:2'])
        programs[name] = {'id': name, 'path': name, 'groups': ['acceptance'],
                          'variants': [{'inputs': [name], 'options': options}]}

    def stdlib_project(path, extra=(), suffix=''):
        name = repo_path(path)
        key = name + suffix
        options = ['--allow-warnings', '--cores:2', '--warn-redundant-assumptions=false']
        programs[key] = {'id': key, 'path': name, 'groups': ['stdlib'],
                         'variants': [{'inputs': [name] + list(extra), 'options': options}]}

    stdlib_project(STD / 'dfyconfig.toml')
    for target in TARGETS:
        folder = STD / 'TargetSpecific'
        files = sorted(repo_path(p) for p in folder.rglob(f'*-{target}*.dfy'))
        if not files:
            raise ValueError(f'no standard library files for {target}')
        stdlib_project(folder / 'dfyconfig.toml', files, '#' + target)
    for path in sorted((ROOT / 'ThirdParty/B3/test').rglob('*.b3')):
        for number, line in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
            if RUN.match(line) and '%verify' in line:
                exclusions.append({'path': repo_path(path), 'line': number,
                                   'reason': 'B3-language lit input has no native Dafny translation'})
    return dict(sorted(programs.items())), exclusions


def select(programs, groups, patterns, shard, limit):
    index, total = shard
    selected = []
    for name, program in programs.items():
        if groups and not set(groups).intersection(program['groups']):
            continue
        if patterns and not any(fnmatchcase(name, pattern) for pattern in patterns):
            continue
        digest = int.from_bytes(hashlib.sha256(name.encode('utf-8')).digest()[:8], 'big')
        if digest % total == index:
            selected.append(program)
    return selected[:limit]


def structured_outcomes(run, labels):
    return {row['name']: labels.get(row['outcome'], 'undecided')
            for row in (run['verification'] or {}).get('verificationResults', [])}


NATIVE = {'Correct': 'verified', 'Errors': 'failed'}
B3 = {'Verified': 'verified', 'Failed': 'failed', 'Unsupported': 'unsupported'}
CAPABILITY = re.compile(r'--verification-backend b3 (?:cannot be combined with |cannot use project options |'
                        r'requires --verification-time-limit)[^\n]*')
TOOL_FAILURE = re.compile(r'The B3 backend did not prove this \w+ \((ToolError|Cancelled)\b')


def successful(run, outcomes):
    return (run['exit'] == 0 and run['verification'] is not None
            and 'verifier finished with' in run['stdout']
            and all(outcome == 'verified' for outcome in outcomes.values()))


def classify(native, b3, owner_of, expected_exit=None):
    """Return a program class, with diagnostic and implementation evidence.

    `expected_exit` is the exit code that the RUN line requires, when it requires a command-line rejection.
    """
    n = structured_outcomes(native, NATIVE)
    b = structured_outcomes(b3, B3)
    for side, run in (('native', native), ('B3', b3)):
        if run.get('process', {}).get('residual_pids'):
            raise ValueError('verifier left live descendants')
        if run['exit'] in (0, 4) and run['verification'] is None:
            # A missing, empty or truncated log is no evidence of a verdict.
            raise ValueError(f"missing structured verification log ({side}: {run.get('verification_log', 'missing')})")
        if run['exit'] == 0 and 'verifier finished with' not in run['stdout']:
            raise ValueError('successful process did not run verification')

    if native['exit'] == b3['exit'] == 2:
        nd = acceptance.parse_diagnostics(native['stdout'])
        bd = acceptance.parse_diagnostics(b3['stdout'])
        if nd == bd and any(d['kind'] == 'Error' for d in nd):
            return AGREE_FAILED, ['shared frontend rejection']
        # An option combination that Dafny rejects before resolution has no
        # source location. Identical output shows the same rejection.
        if not nd and not bd and native['stdout'].strip() and native['stdout'] == b3['stdout']:
            return AGREE_FAILED, ['shared frontend rejection']
    # A command-line rejection that the RUN line itself expects, given
    # identically by both backends. Without that expectation, exit code 1 is
    # more likely a command that the runner built wrongly, and fails below.
    if (expected_exit == 1 and native['exit'] == b3['exit'] == 1
            and native['stdout'].strip() and native['stdout'] == b3['stdout']):
        return AGREE_FAILED, ['shared command-line rejection']
    if b3['exit'] == 1 and (match := CAPABILITY.search(b3['stdout'])):
        return UNSUPPORTED, [match[0]]
    if native['exit'] not in (0, 4, 'timeout') or b3['exit'] not in (0, 4, 'timeout'):
        raise ValueError(f"unexpected verifier exit pair {native['exit']}, {b3['exit']}")

    alarms = [name for name in sorted(n.keys() & b.keys())
              if n[name] == 'failed' and b[name] == 'verified']
    if successful(b3, b) and native['exit'] == 4 and 'failed' in n.values():
        alarms.append('entire program')
    if alarms:
        return ONLY, sorted(set(alarms))
    tool_errors = {row['outcome'] for row in (b3['verification'] or {}).get('verificationResults', [])
                   if row['outcome'] in ('ToolError', 'Cancelled')} | set(TOOL_FAILURE.findall(b3['stdout']))
    if tool_errors:
        return INCONCLUSIVE, [f'B3: {status}' for status in sorted(tool_errors)]
    if 'failed' in n.values() and b3['exit'] == 4:
        report = acceptance.analyze(native, b3, owner_of)
        alarms.extend(item['location'] for item in report['obligations'] if item['class'] == 'ALARM')
    if alarms:
        return ONLY, sorted(set(alarms))

    unsupported, undecided, failures = acceptance.b3_diagnostics(acceptance.parse_diagnostics(b3['stdout']))
    lost = [name for name in sorted(n.keys() & b.keys()) if n[name] == 'verified' and b[name] == 'failed']
    if lost:
        return LOST, lost
    reasons = set(unsupported.values()) | {d['reason'] for d in undecided.values() if d['outcome'] == 'Unsupported'}
    unsupported_reasons = sorted({re.sub(r'needs a request of \d+ bytes, over the worker.s limit of \d+',
                                         'exceeds the worker request size limit', reason) for reason in reasons})
    if unsupported_reasons or 'unsupported' in b.values():
        return UNSUPPORTED, unsupported_reasons or ['structured unsupported result']
    if (native['exit'] == 'timeout' or b3['exit'] == 'timeout'
            or 'undecided' in n.values() or 'undecided' in b.values() or undecided):
        reasons = [f"{side}: {row['outcome']}" for side, run, labels in (('native', native, NATIVE), ('B3', b3, B3))
                   for row in (run['verification'] or {}).get('verificationResults', []) if row['outcome'] not in labels]
        reasons += [f'{side}: process deadline' for side, run in (('native', native), ('B3', b3))
                    if run['exit'] == 'timeout']
        return INCONCLUSIVE, sorted(set(reasons)) or ['undecided obligation']
    if n.keys() != b.keys():
        raise ValueError('the backends selected different implementations')
    if successful(native, n) and successful(b3, b):
        return AGREE_PROVED, []
    native_failures = {acceptance.location(d) for d in acceptance.parse_diagnostics(native['stdout'])
                       if d['kind'] == 'Error'}
    if native['exit'] == b3['exit'] == 4 and n == b and native_failures == failures and 'failed' in n.values():
        return AGREE_FAILED, []
    return INCONCLUSIVE, ['nonmatching verification failures']


def measurements(run, backend):
    log = (run['verification'] or {}).get('verificationResults', [])
    resource_counts = [row.get('resourceCount') for row in log]
    run['measurements'] = {
        'resource_units': sum(resource_counts) if log and None not in resource_counts else None,
        'reported_resource_units': sum(value for value in resource_counts if value is not None),
        'implementations_without_resource_units': resource_counts.count(None),
        'native_assertion_batches': sum(len(row.get('vcResults') or ()) for row in log) if backend == 'native' else None,
        'normalized_input_bytes': None,
        'solver_calls': None,
        'worker_wall_seconds': None,
        'worker_wall_seconds_outside_solver': None,
    }


def run_backend(runner, case, backend):
    if not runner.args.measure:
        run = runner.run(case, backend, structured=True)
        measurements(run, backend)
        return run

    with tempfile.TemporaryDirectory(prefix='b3-differential-measure-') as directory:
        work = Path(directory)
        args = copy(runner.args)
        script = Path(__file__).resolve().with_name('b3-differential-probe.py')

        def wrap(kind, command):
            wrapper = work / kind
            argv = [sys.executable, str(script), kind, directory] + command
            wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(argv) + ' "$@"\n', encoding='utf-8')
            wrapper.chmod(0o700)
            return str(wrapper)

        args.solver = wrap('solver', [str(Path(args.solver).resolve())])
        if backend == 'b3':
            worker = str(Path(args.worker).resolve())
            args.worker = wrap('worker', ['dotnet', worker] if worker.endswith('.dll') else [worker])
        run = acceptance.Runner(args, runner.corpus).run(case, backend, structured=True)
        measurements(run, backend)
        solvers = [json.loads(path.read_text()) for path in work.glob('solver-*.json')]
        workers = [json.loads(path.read_text()) for path in work.glob('worker-*.json')]
        partial_solvers = [p for p in work.glob('solver-*.pending') if not p.with_suffix('.json').exists()]
        partial_workers = [p for p in work.glob('worker-*.pending') if not p.with_suffix('.json').exists()]

        def partial_counts(paths):
            rows = [path.read_text().splitlines() for path in paths]
            latest = [list(map(int, lines[-1].split())) for lines in rows if lines and len(lines[-1].split()) == 2]
            return sum(row[0] for row in latest), sum(row[1] for row in latest)

        pending_checks, pending_solver_size = partial_counts(partial_solvers)
        _, pending_worker_size = partial_counts(partial_workers)
        solver_size = sum(row['input_bytes'] for row in solvers) + pending_solver_size
        worker_size = sum(row['input_bytes'] for row in workers) + pending_worker_size
        calls = sum(row['checks'] for row in solvers) + pending_checks
        runtime_by_parent = {}
        for solver in solvers:
            parent = solver['parent_pid']
            runtime_by_parent[parent] = runtime_by_parent.get(parent, 0) + solver['seconds']
        run['measurements'].update(
            normalized_input_bytes=worker_size if backend == 'b3' else solver_size,
            solver_input_bytes=solver_size,
            solver_calls=calls if not partial_solvers else None,
            solver_calls_observed=calls,
            worker_wall_seconds=sum(row['seconds'] for row in workers) if backend == 'b3' else None,
            worker_wall_seconds_outside_solver=(
                sum(max(0, row['seconds'] - runtime_by_parent.get(row['child_pid'], 0)) for row in workers)
                if backend == 'b3' and not partial_solvers and not partial_workers else None),
            worker_processes=len(workers) + len(partial_workers),
            solver_processes=len(solvers) + len(partial_solvers),
            worker_probes_incomplete=len(partial_workers),
            solver_probes_incomplete=len(partial_solvers),
        )
        return run


def run_program(runner, program):
    variants = []
    for variant in program['variants']:
        case = program | variant | {'explicit_native': True}
        owners = {}
        item = {'options': variant['options'], 'inputs': variant['inputs']}

        def owner_of(symbols, loc):
            for symbol in symbols:
                if symbol not in owners:
                    rerun = runner.run(case, 'native', ['--filter-symbol', symbol + '.'])
                    if rerun['exit'] not in (0, 4):
                        raise ValueError(f"native diagnostic attribution failed for {symbol}")
                    owners[symbol] = {acceptance.location(d) for d in acceptance.parse_diagnostics(rerun['stdout'])
                                      if d['kind'] == 'Error'}
                if loc in owners[symbol]:
                    return symbol
            return None

        try:
            item['native'] = native = run_backend(runner, case, 'native')
            item['b3'] = b3 = run_backend(runner, case, 'b3')
            item['class'], item['details'] = classify(native, b3, owner_of, variant.get('expected_exit'))
            item['timed_out'] = [side for side, run in (('native', native), ('b3', b3)) if run['exit'] == 'timeout']
            item['b3_seconds'] = b3.get('process', {}).get('elapsed_seconds')
            if item['timed_out']:
                item['error'] = DEADLINE_ERROR
            elif set(item['details']).intersection(('B3: ToolError', 'B3: Cancelled')):
                item['error'] = TOOL_ERROR
        except (OSError, ValueError) as error:
            item['error'] = str(error)
        variants.append(item)
    found = {item.get('class') for item in variants}
    # Preserve all non-agreeing variants in the ledger, even when a different
    # variant determines the program's headline class.
    order = (ONLY, LOST, UNSUPPORTED, INCONCLUSIVE, AGREE_FAILED, AGREE_PROVED)
    return {'id': program['id'], 'groups': program['groups'], 'variants': variants,
            'class': next((cls for cls in order if cls in found), None)}


def observed_differences(record):
    return [{'variant': i, 'class': run['class'], 'details': run['details']}
            for i, run in enumerate(record['variants'], 1) if run.get('class') in DIFFERENCES]


def load_ledger(path):
    rows = {}
    for row in json.loads(path.read_text(encoding='utf-8')):
        name = row['program']
        if name in rows:
            raise ValueError(f'duplicate ledger row: {name}')
        if not row['explanation'].strip() or not row['reference'].strip():
            raise ValueError(f'ledger row needs an explanation and reference: {name}')
        if not row['differences'] or any(d['class'] not in DIFFERENCES for d in row['differences']):
            raise ValueError(f'invalid ledger differences: {name}')
        if any(d['class'] == ONLY for d in row['differences']):
            if not re.fullmatch(ISSUE_URL, row['reference']):
                raise ValueError(f'B3-only success needs a fork issue URL: {name}')
            if any(not d.get('details') for d in row['differences'] if d['class'] == ONLY):
                raise ValueError(f'B3-only success needs exact evidence: {name}')
        if any(TOOL_ERROR_DETAIL in d['details'] for d in row['differences']):
            if not re.fullmatch(ISSUE_URL, row['reference']):
                raise ValueError(f'B3 tool error needs a fork issue URL: {name}')
        rows[name] = row
    return rows


def reviewed_success(record, ledger):
    row = ledger.get(record['id'])
    return bool(row and row['differences'] == observed_differences(record))


def load_deadlines(path):
    rows = {}
    for row in json.loads(path.read_text(encoding='utf-8')):
        key = (row['program'], row['variant'])
        if key in rows:
            raise ValueError(f'duplicate deadline entry: {key[0]} variant {key[1]}')
        if not isinstance(row['variant'], int) or row['variant'] < 1 or row['reason'] != DEADLINE_REASON:
            raise ValueError(f'deadline entry needs a variant and the reason {DEADLINE_REASON!r}: {key[0]}')
        rows[key] = row
    return rows


def b3_exceeded_deadline(item):
    """Whether B3 alone was interrupted, at no less than the default process cap."""
    if item.get('error') != DEADLINE_ERROR:
        return False
    sides = item.get('timed_out')
    seconds = item.get('b3_seconds')
    if sides is None:
        # Records written before these fields existed.
        sides = [side for side in ('native', 'b3') if item.get(side, {}).get('exit') == 'timeout']
        seconds = item.get('b3', {}).get('process', {}).get('elapsed_seconds')
    return sides == ['b3'] and seconds is not None and seconds >= DEADLINE_SECONDS


def audit(records, ledger, program_ids, deadlines=None):
    deadlines = deadlines or {}
    errors = [f'stale ledger row (program removed): {key}' for key in sorted(ledger.keys() - program_ids)]
    errors += [f'stale deadline entry (program removed): {name} variant {variant}'
               for name, variant in sorted(deadlines) if name not in program_ids]
    alarms = []
    for record in records:
        name = record['id']
        reviewed = reviewed_success(record, ledger)
        listed = {variant for program, variant in deadlines if program == name}
        errors += [f'stale deadline entry: {name} variant {variant}' for variant in sorted(listed)
                   if variant > len(record['variants']) or not b3_exceeded_deadline(record['variants'][variant - 1])]
        # A B3 tool error is a defect of the backend. A row may record it only
        # with a fork issue, and only while the evidence matches exactly. A
        # reviewed deadline entry excuses only B3's own interruption at the cap.
        failures = [item['error'] for i, item in enumerate(record['variants'], 1) if 'error' in item
                    and not (reviewed and item['error'] == TOOL_ERROR and item['details'] == [TOOL_ERROR_DETAIL])
                    and not (i in listed and b3_exceeded_deadline(item))]
        if failures:
            errors.extend(f'{name}: {failure}' for failure in failures)
        if not reviewed:
            for i, item in enumerate(record['variants'], 1):
                if item.get('class') == ONLY:
                    alarms.append({'program': name, 'variant': i, 'details': item['details']})
        row = ledger.get(name)
        differences = observed_differences(record)
        if row is None and any(d['class'] != ONLY for d in differences):
            errors.append(f'unexplained difference: {name}')
        elif row is not None and row['differences'] != differences:
            errors.append(f'stale ledger row: {name}')
    return alarms, errors


def parse_shard(text):
    try:
        index, total = map(int, text.split('/'))
        if 0 <= index < total:
            return index, total
    except ValueError:
        pass
    raise argparse.ArgumentTypeError('use zero-based I/N with 0 <= I < N')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dafny', default=str(DRIVER))
    parser.add_argument('--worker', default=str(WORKER))
    parser.add_argument('--solver', default=os.environ.get('Z3') or str(ROOT / acceptance.SOLVER))
    parser.add_argument('--ledger', type=Path, default=LEDGER)
    parser.add_argument('--deadlines', type=Path, default=DEADLINES,
                        help='reviewed invocations that B3 cannot finish within the default process cap')
    parser.add_argument('--output', type=Path, required=True, help='write private JSON evidence to this directory')
    parser.add_argument('--group', choices=GROUPS, action='append')
    parser.add_argument('--select', action='append', metavar='GLOB', help='select repository-relative program ids')
    parser.add_argument('--shard', type=parse_shard, default=(0, 1), metavar='I/N')
    parser.add_argument('--limit', type=int)
    parser.add_argument('-j', '--jobs', type=int, choices=(1, 2, 3), default=2)
    parser.add_argument('--case-timeout', type=int, default=900)
    parser.add_argument('--stop-on-alarm', action='store_true', help='stop scheduling after the first unreviewed B3-only success')
    parser.add_argument('--list', action='store_true', help='only write the selected corpus and exclusions')
    parser.add_argument('--measure', action='store_true', help='observe solver traffic and B3 worker requests')
    parser.add_argument('--rescore', type=Path, help='check the ledger against an existing programs.jsonl')
    args = parser.parse_args(argv)
    if args.case_timeout <= 0 or (args.limit is not None and args.limit <= 0):
        parser.error('limits must be positive')
    programs, exclusions = corpus()
    selected = select(programs, args.group, args.select, args.shard, args.limit)
    if not selected:
        parser.error('selection is empty')
    selected.sort(key=lambda program: (
        not program['path'].endswith('.dfy'),
        'b3' not in program['groups'],
        'acceptance' not in program['groups'],
        'soundness' not in program['groups'],
        program['id'],
    ))
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'plan.json').write_text(json.dumps({'selected': selected, 'exclusions': exclusions}, indent=2) + '\n')
    if args.list:
        print(f'Selected {len(selected)} of {len(programs)} programs')
        return 0

    ledger = load_ledger(args.ledger)
    deadlines = load_deadlines(args.deadlines)
    if args.rescore:
        expected = {program['id']: program for program in selected}
        records = []
        seen = set()
        for line in args.rescore.read_text(encoding='utf-8').splitlines():
            record = json.loads(line)
            name = record['id']
            if name not in expected or name in seen:
                parser.error(f'rescore input contains an unexpected or duplicate program: {name}')
            configured = expected[name]['variants']
            actual = record['variants']
            if all('inputs' in variant for variant in actual):
                if [(v['inputs'], v['options']) for v in configured] != [(v['inputs'], v['options']) for v in actual]:
                    parser.error(f'rescore invocation changed: {name}')
            seen.add(name)
            records.append(record)
        return report(args.output, records, ledger, programs.keys(), len(selected), deadlines)

    solver_version = subprocess.check_output([args.solver, '--version'], text=True).strip()
    if not re.match(r'^Z3 version 5\.1\.0(?:\b|$)', solver_version):
        parser.error(f'expected Z3 5.1.0, got {solver_version}')
    args.cancel = Event()
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: args.cancel.set())
    runner = acceptance.Runner(args, {'default_options': []})
    dafny_version = subprocess.check_output(runner.dafny + ['--version'], text=True).strip()
    if not re.match(r'^4\.11\.0(?:\b|$)', dafny_version):
        parser.error(f'expected Dafny 4.11.0, got {dafny_version}')
    source_revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    driver_path = Path(runner.dafny[-1])
    (args.output / 'toolchain.json').write_text(json.dumps({
        'source_revision': source_revision,
        'dafny': dafny_version, 'z3': solver_version, 'worker': args.worker,
        'driver_sha256': hashlib.sha256(driver_path.read_bytes()).hexdigest() if driver_path.is_file() else None,
        'worker_sha256': hashlib.sha256(Path(args.worker).read_bytes()).hexdigest(),
        'solver_sha256': hashlib.sha256(Path(args.solver).read_bytes()).hexdigest(),
    }, indent=2) + '\n')
    # Append each completed program so an interrupted run retains its evidence.
    records = []
    with (args.output / 'programs.jsonl').open('w') as stream, concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        queue = iter(selected)
        pending = {pool.submit(run_program, runner, program): program for program in
                   (next(queue, None) for _ in range(args.jobs)) if program is not None}
        stop = False
        while pending:
            done, _ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                program = pending.pop(future)
                try:
                    record = future.result()
                except (OSError, ValueError) as error:
                    record = {'id': program['id'], 'groups': program['groups'], 'class': None,
                              'variants': [{'error': str(error)}]}
                stream.write(json.dumps(record) + '\n')
                records.append(record | {'variants': [
                    {key: value for key, value in variant.items() if key in ('class', 'details', 'error', 'timed_out', 'b3_seconds')}
                    for variant in record['variants']
                ]})
                stop |= bool(args.stop_on_alarm and record['class'] == ONLY and not reviewed_success(record, ledger))
            stream.flush()
            if not stop and not args.cancel.is_set():
                for _ in done:
                    if (program := next(queue, None)) is not None:
                        pending[pool.submit(run_program, runner, program)] = program
    return report(args.output, records, ledger, programs.keys(), len(selected), deadlines)


def report(output, records, ledger, program_ids, selected, deadlines=None):
    records.sort(key=lambda record: record['id'])
    alarms, errors = audit(records, ledger, program_ids, deadlines)
    exceeded = [{'program': record['id'], 'variant': i} for record in records
                for i, item in enumerate(record['variants'], 1)
                if (record['id'], i) in (deadlines or {}) and b3_exceeded_deadline(item)]
    counts = {cls: sum(record['class'] == cls for record in records) for cls in CLASSES}
    reviewed = [{'program': record['id'], 'reference': ledger[record['id']]['reference'],
                 'differences': [d for d in observed_differences(record) if d['class'] == ONLY]}
                for record in records if record['class'] == ONLY and reviewed_success(record, ledger)]
    summary = {'B3-only successes': alarms, 'reviewed B3-only successes': reviewed,
               f'reviewed invocations where {DEADLINE_REASON}': exceeded,
               'counts': counts, 'selected': selected, 'completed': len(records),
               'unclassified': sum(r['class'] is None for r in records), 'errors': errors}
    (output / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps({**summary, 'errors': len(errors)}, indent=2))
    return 1 if alarms or errors or len(records) != selected else 0


if __name__ == '__main__':
    sys.exit(main())
