#!/usr/bin/env python3
"""Audit complete logical scope records, or refresh the checked width counts.

Examples:
  native-test-shards.py compare ORIGINAL_OUTPUT SHARD_OUTPUT...
  native-test-shards.py catalog DRIVER OUTPUT [DRIVER OUTPUT ...]

compare accepts the original driver's CSV output even before it wrote coverage.json.
Runtime verification scaffolding is checked by each driver's runtime oracle gate;
compare checks the actual runtime oracle vectors separately.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path

from native_test_shards import CATALOG


def logical_records(folder):
    result = Counter()
    for path in Path(folder).glob('*.csv'):
        if 'runtime' in path.stem:
            continue
        with path.open(encoding='utf-8-sig') as stream:
            for row in csv.DictReader(stream):
                result[path.stem, row['TestResult.DisplayName'],
                       row['TestResult.Outcome']] += 1
    # Keep the shared option-off check exactly once.
    if (Path(folder)/'option-off.log').exists():
        result['option-off', 'disabled feature', 'rejected'] += 1
    return result


def runtime_records(folder):
    result = Counter()
    # Rotation has a per-resolver C# oracle; other runtime families run the
    # same generated oracle in both C# and JavaScript.
    for path in Path(folder).glob('*-runtime.log'):
        result.update((path.name, line) for line in path.read_text().splitlines() if line.startswith('ROT,'))
    expected = Path(folder)/'runtime.expected'
    if expected.exists():
        result.update(('runtime.expected', line) for line in expected.read_text().splitlines())
    return result


def compare(original, shards):
    assert logical_records(original), 'no original scope records'
    for read in (logical_records, runtime_records):
        before = read(original)
        after = sum((read(p) for p in shards), Counter())
        assert before == after, (read.__name__, 'missing', before-after, 'extra', after-before)
        print(read.__name__+': '+str(sum(before.values()))+' records preserved')


def catalog(pairs):
    assert len(pairs)%2 == 0, 'expected DRIVER OUTPUT pairs'
    result = {}
    for driver, output in zip(pairs[::2], pairs[1::2]):
        cases = {}
        for name, case in json.loads((Path(output)/'coverage.json').read_text()).items():
            if 'runtime' in name:
                continue
            counts = {}
            for member in case['members'].values():
                counts.setdefault(str(member['width']), Counter()).update(member['outcomes'])
            cases[name] = {'source_hash': case['source_hash'], 'counts': counts}
        previous = result.setdefault(driver, {})
        for name, case in cases.items():
            assert name not in previous or previous[name] == case
            previous[name] = case
    CATALOG.write_text(json.dumps(result, indent=1, sort_keys=True)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    audit = sub.add_parser('compare')
    audit.add_argument('original', type=Path)
    audit.add_argument('shards', nargs='+', type=Path)
    refresh = sub.add_parser('catalog')
    refresh.add_argument('pairs', nargs='+')
    args = parser.parse_args()
    if args.command == 'compare':
        compare(args.original, args.shards)
    else:
        catalog(args.pairs)
