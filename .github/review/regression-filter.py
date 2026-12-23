#!/usr/bin/env python3
"""Partition the standing regression manifest without losing or duplicating tests.

    regression-filter.py all|portable|linux          the harness filter of a partition
    regression-filter.py portable --shard N --of K   the filter of shard N (0-based) of K
    regression-filter.py check-shards K              check that the K shards partition `portable`
    regression-filter.py weigh LOG...                rewrite regression-weights.tsv from harness logs

The portable partition is split into shards by a greedy balance over the relative
weights in `regression-weights.tsv`.  A selector without a weight gets the median
weight, so a new fragment needs no weight.  The harness matches `DisplayName~S` as a
substring; a selector contained in another selects that one's tests too, so such
selectors always share a shard, and no test runs in two shards.
"""
from pathlib import Path
import re
import sys

WEIGHTS = 'regression-weights.tsv'
CONTROLS = '@controls'  # The load of the job's other steps, which run in shard 0 only.


def entries(path):
    rows = [row.strip() for row in path.read_text().splitlines() if row.strip() and not row.startswith('#')]
    if len(rows) != len(set(rows)):
        raise ValueError('Duplicate regression entry: ' + str(path))
    return rows


def partition(directory):
    manifest = directory / 'regressions.d'
    all_tests = []
    for path in sorted(manifest.rglob('*.txt')):
        rows = entries(path)
        expected = path.relative_to(manifest).as_posix().removesuffix('.txt')
        if rows != [expected]:
            raise ValueError('Expected one regression matching its fragment path: ' + str(path))
        all_tests.extend(rows)
    if not all_tests:
        raise ValueError('Empty regression manifest')
    linux = entries(directory / 'regressions-linux')
    if not set(linux) <= set(all_tests):
        raise ValueError('Linux regression is not in the standing manifest')
    portable = [name for name in all_tests if name not in linux]
    if not portable or not linux:
        raise ValueError('Empty regression partition')
    return {'all': all_tests, 'portable': portable, 'linux': linux}


def weights(directory):
    """Relative weights by selector; only their ratios matter."""
    path = directory / WEIGHTS
    result = {}
    if not path.exists():
        return result
    for number, row in enumerate(path.read_text().splitlines(), 1):
        if not row.strip() or row.startswith('#'):
            continue
        weight, _, name = row.partition('\t')
        if not re.fullmatch(r'\d+', weight) or not name or name in result:
            raise ValueError(f'{path}:{number}: expected a unique "WEIGHT<TAB>SELECTOR" row')
        result[name] = int(weight)
    return result


def groups(selectors):
    """Selectors that must share a shard: one contained in another, transitively."""
    parent = list(range(len(selectors)))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, a in enumerate(selectors):
        for j, b in enumerate(selectors):
            if i != j and a in b:
                parent[root(i)] = root(j)
    members = {}
    for i, name in enumerate(selectors):
        members.setdefault(root(i), []).append(name)
    return list(members.values())


def shards(selectors, count, weight):
    """Deterministic greedy balance: heaviest group first, onto the lightest shard (lowest index on ties)."""
    if count < 1:
        raise ValueError('At least one shard')
    known = sorted(weight[name] for name in selectors if name in weight)
    default = known[len(known) // 2] if known else 1
    cost = lambda group: sum(weight.get(name, default) for name in group)
    loads = [0] * count
    loads[0] = weight.get(CONTROLS, 0)
    chosen = {}
    for group in sorted(groups(selectors), key=lambda g: (-cost(g), min(g))):
        shard = min(range(count), key=lambda k: (loads[k], k))
        loads[shard] += cost(group)
        for name in group:
            chosen[name] = shard
    # Manifest order within each shard.
    return [[name for name in selectors if chosen[name] == k] for k in range(count)], loads


def check(selectors, parts):
    """Every selected test is in exactly one shard, and no selector reaches into another shard."""
    flat = [name for part in parts for name in part]
    if len(flat) != len(set(flat)):
        raise ValueError('A regression is in more than one shard')
    if set(flat) != set(selectors):
        raise ValueError('The shards do not cover the regressions exactly')
    owner = {name: k for k, part in enumerate(parts) for name in part}
    for a in selectors:
        for b in selectors:
            if a != b and a in b and owner[a] != owner[b]:
                raise ValueError(f'{a} also selects {b}, which is in another shard')


def filter_of(names):
    return '|'.join('DisplayName~' + name for name in names)


DURATION = re.compile(r'(\d+(?:\.\d+)?)\s*(ms|s|m|h)\b')
RESULT = re.compile(r'^(?:\S+ )?\s*(?:Passed|Failed|Skipped) (.*) \[([^\]]*)\]$')


def seconds(text):
    if text.strip().startswith('<'):
        return 0.0
    return sum(float(n) * {'ms': 0.001, 's': 1, 'm': 60, 'h': 3600}[u] for n, u in DURATION.findall(text))


def weigh(directory, logs):
    """Weights proportional to each selector's summed test durations in the given job logs
    (the named-regression step's results only), scaled to a total of about 10,000.

    The `@controls` row is kept; it is set by hand to the other steps' share of shard 0."""
    selectors = partition(directory)['portable']
    totals = dict.fromkeys(selectors, 0.0)
    for log in logs:
        inside = False  # Only the named-regression step's results count.
        for line in Path(log).read_text(errors='replace').splitlines():
            if 'regression-filter.py portable' in line:
                inside = True
            elif 'Total tests:' in line:
                inside = False
            match = inside and RESULT.match(line)
            if match:
                for name in selectors:
                    if name in match[1]:
                        totals[name] += seconds(match[2])
    scale = 10000 / (sum(totals.values()) or 1)
    old = weights(directory)
    rows = [f'{max(1, round(totals[name] * scale))}\t{name}' for name in selectors]
    if CONTROLS in old:
        rows.insert(0, f'{old[CONTROLS]}\t{CONTROLS}')
    path = directory / WEIGHTS
    header = [row for row in path.read_text().splitlines() if row.startswith('#')] if path.exists() else []
    path.write_text('\n'.join(header + rows) + '\n')


def main(argv):
    directory = Path(__file__).parent
    if argv and argv[0] == 'weigh':
        weigh(directory, argv[1:])
        return
    if argv and argv[0] == 'check-shards':
        count = int(argv[1])
        selectors = partition(directory)['portable']
        parts, loads = shards(selectors, count, weights(directory))
        check(selectors, parts)
        for k, part in enumerate(parts):
            print(f'shard {k} of {count}: {len(part)} regressions, relative load {loads[k]}')
        return
    name = argv[0]
    selected = partition(directory)[name]
    if argv[1:]:
        if name != 'portable' or len(argv) != 5 or argv[1] != '--shard' or argv[3] != '--of':
            raise SystemExit('usage: regression-filter.py portable --shard N --of K')
        shard, count = int(argv[2]), int(argv[4])
        if not 0 <= shard < count:
            raise SystemExit('shard out of range')
        parts, _ = shards(selected, count, weights(directory))
        check(selected, parts)
        selected = parts[shard]
    print(filter_of(selected))


if __name__ == '__main__':
    main(sys.argv[1:])
