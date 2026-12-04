"""Width selection for the checked native-bitvector regression drivers.

The scope catalog records logical checks, never resource or timing measurements.
Common support belongs to width 8; a native module belongs to its named width.
The default remains the original, unfiltered qualification run.
"""
import argparse
from fnmatch import fnmatchcase
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ALL_WIDTHS = (8, 16, 32, 64)
CATALOG = Path(__file__).with_name('native-test-shard-scopes.json')


def parse_widths(value):
    try:
        widths = tuple(int(w) for w in value.split(','))
    except ValueError as error:
        raise argparse.ArgumentTypeError('expected comma-separated native widths') from error
    if not widths or len(set(widths)) != len(widths) or any(w not in ALL_WIDTHS for w in widths):
        raise argparse.ArgumentTypeError('widths must be distinct members of 8,16,32,64')
    return widths


def add_widths(parser):
    parser.add_argument('--widths', type=parse_widths, default=ALL_WIDTHS,
                        help='native widths to check (comma separated; default: all)')


def module_width(name):
    if str(name).isdigit() and int(name) in ALL_WIDTHS:
        return int(name)
    match = re.search(r'IntegerBitwiseNative\w*?(\d+)(?:\.|$)', str(name))
    return int(match[1]) if match and int(match[1]) in ALL_WIDTHS else 8


def source_hash(path):
    """Include the proof closure, without including checkout-specific paths."""
    seen = {}
    def visit(file):
        file = file.resolve()
        if file in seen:
            return
        text = file.read_text()
        normalized = re.sub(r'(include ")[^"\n]*/([^/"\n]+")', r'\1\2', text)
        seen[file] = (file.name, normalized)
        for include in re.findall(r'^include "([^"]+)"', text, re.M):
            visit(file.parent / include)
    visit(Path(path))
    return hashlib.sha256(json.dumps(sorted(seen.values())).encode()).hexdigest()


def member_name(display):
    return display.split(' (', 1)[0]


def source_members(path):
    """Flat generated fixtures: retain the original declaration and line identities."""
    text = Path(path).read_text()
    aliases = dict(re.findall(r'^import (\w+)\s*=\s*([\w.]+)', text, re.M))
    headers = list(re.finditer(r'^(?:lemma|method|function|newtype)\s+(?:\{:[^}]+\}\s*)*(\w+)', text, re.M))
    result = []
    for i, header in enumerate(headers):
        stop = headers[i+1].start() if i+1 < len(headers) else len(text)
        region = text[header.start():stop]
        # Helper controls use stable declaration indices rather than a word width.
        helpers = re.findall(r'\b([TC]\d+)\.', region)
        width = None
        if helpers:
            width = module_width(aliases[helpers[-1]])
        if width is None:
            match = re.search(r'(8|16|32|64)(?:_|$)', header[1])
            if match:
                width = int(match[1])
        if width is None:
            native = [aliases[a] for a in re.findall(r'\b([A-Za-z]\d+)\.', region) if a in aliases]
            width = module_width(native[0]) if native else 8
        result.append((header[1], width, text.count('\n', 0, header.start())+1,
                       text.count('\n', 0, stop)+1))
    return result


def scope_width(name, path):
    if name.startswith('Std.'):
        return module_width(name)
    matches = [w for member, w, _, _ in source_members(path) if member == name]
    assert len(matches) == 1, (name, path, matches)
    return matches[0]


class WidthShard:
    def __init__(self, driver, widths, output):
        self.driver = driver
        self.widths = tuple(widths)
        self.output = Path(output)
        self.active = set(widths) != set(ALL_WIDTHS)
        self.catalog = json.loads(CATALOG.read_text())[driver] if self.active else {}
        self.coverage = {}

    def owns(self, module):
        return module_width(module) in self.widths

    def expected(self, name, original):
        if not self.active:
            return original
        if name.endswith('-runtime-input'):
            return len(self.widths)+1
        if name not in self.catalog:  # Individually selected mutation or its baseline.
            return original
        counts = self.catalog[name]['counts']
        total = sum(sum(c.values()) for c in counts.values())
        if original is not None:
            assert total == original, (name, total, original)
        return sum(sum(c.values()) for w, c in counts.items() if int(w) in self.widths)

    def prepare(self, name, path, options, errors=()):
        if self.active and name.startswith(('legacy-', 'refreshed-')) and 'runtime' not in name:
            assert name in self.catalog, (self.driver, name, 'missing scope catalog entry')
        if not self.active or name not in self.catalog:
            return list(options), set(errors)
        entry = self.catalog[name]
        assert source_hash(path) == entry['source_hash'], (self.driver, name, 'scope catalog needs updating')
        members = source_members(path)
        selected = {n for n, w, _, _ in members if w in self.widths}
        patterns = {'*'+n+'*' for n in selected}
        # Included proof closures are partitioned too. Non-native support
        # modules belong to width 8, exactly once across the four shards.
        def modules(file, included):
            text = Path(file).read_text()
            for module in re.findall(r'^module ([\w.]+)\s*\{', text, re.M):
                if self.owns(module):
                    patterns.add('*'+module.rsplit('.', 1)[-1]+'.*')
            if included:
                for include in re.findall(r'^include "([^"]+)"', text, re.M):
                    modules(Path(file).parent/include, True)
        # Library declarations are indented; the flat generated fixtures above
        # have no modules and only their selected top-level members are checked.
        modules(path, '--verify-included-files' in options)
        assert patterns, (self.driver, name, self.widths)
        filters = [v for pattern in sorted(patterns) for v in ('--boogie', '/proc:'+pattern)]
        # Indexed witness names may be prefixes of other widths' witnesses.
        # Exclude only actual overmatches, and check that no selected member
        # could be excluded in turn. Counts below check the verifier's result.
        excluded = {'*'+n+'*' for n, w, _, _ in members if w not in self.widths
                    and any(fnmatchcase(n+' (correctness)', p) for p in patterns)}
        assert not any(fnmatchcase(n+' (correctness)', p) for n in selected for p in excluded), \
            (self.driver, name, 'ambiguous control-name prefixes')
        filters += [v for pattern in sorted(excluded) for v in ('--boogie', '/noProc:'+pattern)]
        selected_errors = {line for line in errors
                           if any(start <= line < end and member in selected
                                  for member, _, start, end in members)}
        assert not errors or members, (name, 'missing generated declarations')
        return [*options, *filters], selected_errors

    def record(self, name, path, rows):
        actual = {}
        owners = {n: w for n, w, _, _ in source_members(path)}
        def width_of(member):
            return module_width(member) if member.startswith("Std.") else owners[member]
        for row in rows:
            member = member_name(row['TestResult.DisplayName'])
            actual.setdefault(member, Counter())[row['TestResult.Outcome']] += 1
        if self.active and name in self.catalog:
            counts = {}
            for member, outcomes in actual.items():
                width = str(width_of(member))
                counts.setdefault(width, Counter()).update(outcomes)
            expected = {w: c for w, c in self.catalog[name]['counts'].items() if int(w) in self.widths}
            assert counts == expected, (self.driver, name, counts, expected)
        self.coverage[name] = {'source_hash': source_hash(path), 'members': {
            n: {'width': width_of(n), 'outcomes': dict(c)} for n, c in sorted(actual.items())}}
        (self.output/'coverage.json').write_text(json.dumps(self.coverage, indent=2)+'\n')
