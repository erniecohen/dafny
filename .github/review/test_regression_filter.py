import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('filters', Path(__file__).with_name('regression-filter.py'))
filters = importlib.util.module_from_spec(spec)
spec.loader.exec_module(filters)


class RegressionPartitionTests(unittest.TestCase):
    def fragment(self, root, name, text=None):
        path = root / 'regressions.d' / (name + '.txt')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text if text is not None else name + '\n')
        return path

    def test_complete_disjoint_partition(self):
        result = filters.partition(Path(__file__).parent)
        self.assertEqual(set(result['portable']) | set(result['linux']), set(result['all']))
        self.assertFalse(set(result['portable']) & set(result['linux']))
        self.assertEqual(len(result['all']), len(set(result['all'])))
        self.assertEqual(result['linux'], ['dafny0/CoinductiveProofs.dfy'])

    def test_fragments_are_sorted_and_allow_comments(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fragment(root, 'z/b.dfy', '# Explanation\n\nz/b.dfy\n')
            self.fragment(root, 'a.dfy')
            (root / 'regressions-linux').write_text('z/b.dfy\n')
            self.assertEqual(filters.partition(root), {
                'all': ['a.dfy', 'z/b.dfy'], 'portable': ['a.dfy'], 'linux': ['z/b.dfy']})

    def test_unknown_linux_entry_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fragment(root, 'a.dfy')
            (root / 'regressions-linux').write_text('b.dfy\n')
            with self.assertRaisesRegex(ValueError, 'not in the standing manifest'):
                filters.partition(root)

    def test_fragment_must_contain_exactly_its_own_test(self):
        for text in ['', '# comment only\n', 'b.dfy\n', 'a.dfy\nb.dfy\n', 'a.dfy\na.dfy\n']:
            with self.subTest(text=text), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                self.fragment(root, 'a.dfy', text)
                with self.assertRaises(ValueError):
                    filters.partition(root)

    def test_missing_manifest_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, 'Empty regression manifest'):
                filters.partition(Path(tmp))

    def test_old_manifest_and_readers_are_absent(self):
        review = Path(__file__).resolve().parent
        self.assertFalse((review / 'regressions').exists(), 'Use one fragment per test')
        # Check workflow shell readers and Python/shell path literals, including
        # relative Python paths. Job names and regressions-linux are unrelated.
        old_path = r'\.github/review/regressions(?![\w.-])'
        relative_path = r'''(?:/\s*|(?:Path|open|with_name|joinpath)\(\s*)['"]regressions['"]'''
        readers = [*review.rglob('*.py'), *review.rglob('*.sh'),
                   *review.with_name('workflows').glob('*.yml'),
                   *review.with_name('workflows').glob('*.yaml')]
        for path in readers:
            if path.resolve() == Path(__file__).resolve():
                continue
            with self.subTest(reader=path.name):
                self.assertNotRegex(path.read_text(), old_path + '|' + relative_path)

    def test_workflows_use_the_shared_filter(self):
        workflows = Path(__file__).resolve().parents[1] / 'workflows'
        for name, partition in [('review.yml', 'portable --shard "$SHARD" --of 4'), ('review.yml', 'linux'),
                                ('platform-parity.yml', 'all')]:
            with self.subTest(workflow=name, partition=partition):
                self.assertIn('filter=$(python3 .github/review/regression-filter.py ' + partition + ')',
                              (workflows / name).read_text())


class RegressionShardTests(unittest.TestCase):
    def test_standing_shards_partition_the_portable_regressions(self):
        directory = Path(__file__).parent
        selectors = filters.partition(directory)['portable']
        parts, loads = filters.shards(selectors, 4, filters.weights(directory))
        filters.check(selectors, parts)
        self.assertEqual(sorted(name for part in parts for name in part), sorted(selectors))
        for a in range(4):
            self.assertTrue(parts[a])
            for b in range(a + 1, 4):
                self.assertFalse(set(parts[a]) & set(parts[b]))
        self.assertLess(max(loads), 1.25 * min(loads), loads)

    def test_shard_filters_join_to_the_full_filter(self):
        directory = Path(__file__).parent
        full = filters.partition(directory)['portable']
        parts, _ = filters.shards(full, 4, filters.weights(directory))
        joined = [term for part in parts for term in filters.filter_of(part).split('|')]
        self.assertCountEqual(joined, filters.filter_of(full).split('|'))

    def test_weights_cover_most_standing_selectors(self):
        # A selector without a row is balanced at the median weight, so a new regression test needs no
        # edit here.  Only a stale file, where most selectors have no row, asks for a refresh.
        directory = Path(__file__).parent
        weights = filters.weights(directory)
        self.assertIn(filters.CONTROLS, weights)
        portable = set(filters.partition(directory)['portable'])
        missing = portable - set(weights)
        self.assertLessEqual(len(missing), len(portable) // 10,
                             'refresh regression-weights.tsv (regression-filter.py weigh)')

    def test_balance_is_deterministic_and_greedy(self):
        weight = {'a': 5, 'b': 4, 'c': 3, 'd': 3, filters.CONTROLS: 2}
        parts, loads = filters.shards(['d', 'c', 'b', 'a', 'e'], 2, weight)
        # e has the median weight 4.  Heaviest first (ties by name) onto the lightest shard (ties
        # to the lower index): a->1, b->0, e->1, c->0, d->0.  Each shard keeps manifest order.
        self.assertEqual(parts, [['d', 'c', 'b'], ['a', 'e']])
        self.assertEqual(loads, [12, 9])
        self.assertEqual(filters.shards(['d', 'c', 'b', 'a', 'e'], 2, weight), (parts, loads))

    def test_selectors_that_contain_each_other_share_a_shard(self):
        weight = {'x.dfy': 10, 'ax.dfy': 10, 'bax.dfy': 10, 'y.dfy': 10}
        selectors = ['ax.dfy', 'bax.dfy', 'x.dfy', 'y.dfy']
        for count in [2, 3, 4]:
            parts, _ = filters.shards(selectors, count, weight)
            filters.check(selectors, parts)
            owner = {name: k for k, part in enumerate(parts) for name in part}
            self.assertEqual(owner['x.dfy'], owner['ax.dfy'])
            self.assertEqual(owner['x.dfy'], owner['bax.dfy'])

    def test_check_rejects_lost_duplicated_or_split_selectors(self):
        with self.assertRaisesRegex(ValueError, 'cover'):
            filters.check(['a', 'b'], [['a'], []])
        with self.assertRaisesRegex(ValueError, 'more than one'):
            filters.check(['a', 'b'], [['a', 'b'], ['a']])
        with self.assertRaisesRegex(ValueError, 'cover'):
            filters.check(['a'], [['a'], ['z']])
        with self.assertRaisesRegex(ValueError, 'another shard'):
            filters.check(['x.dfy', 'ax.dfy'], [['x.dfy'], ['ax.dfy']])

    def test_malformed_weights_are_rejected(self):
        for text in ['x\ta.dfy\n', '1\n', '1\ta.dfy\n2\ta.dfy\n']:
            with self.subTest(text=text), tempfile.TemporaryDirectory() as tmp:
                (Path(tmp) / filters.WEIGHTS).write_text(text)
                with self.assertRaises(ValueError):
                    filters.weights(Path(tmp))

    def test_weigh_counts_only_the_regression_step(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ['a.dfy', 'b.dfy', 'C', 'L.dfy']:
                path = root / 'regressions.d' / (name + '.txt')
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(name + '\n')
            (root / 'regressions-linux').write_text('L.dfy\n')
            (root / filters.WEIGHTS).write_text('# header\n7\t@controls\n')
            log = root / 'job.log'
            log.write_text('\n'.join([
                't   Passed X.C.Earlier [9 s]',
                't ##[group]Run filter=$(python3 .github/review/regression-filter.py portable --shard "$SHARD" --of 4)',
                't   Passed a.dfy [1 m 30 s]',
                't   Passed b.dfy [30 s]',
                't   Passed Ns.C.One [< 1 ms]',
                't Total tests: 3',
                't   Passed Y.C.Later [9 s]']) + '\n')
            filters.weigh(root, [log])
            self.assertEqual((root / filters.WEIGHTS).read_text(),
                             '# header\n7\t@controls\n1\tC\n7500\ta.dfy\n2500\tb.dfy\n')
            self.assertEqual(filters.weights(root), {'@controls': 7, 'C': 1, 'a.dfy': 7500, 'b.dfy': 2500})


if __name__ == '__main__':
    unittest.main()
