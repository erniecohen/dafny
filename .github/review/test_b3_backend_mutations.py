import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('b3_backend_mutations', ROOT / 'Scripts/b3-backend-mutations.py')
mutations = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mutations)


def misplaced(table, root):
    """The mutations whose pattern does not occur exactly once in its source file, each with its count."""
    sources = {}
    result = []
    for name, relative, original, _ in table:
        if relative not in sources:
            sources[relative] = (root / relative).read_text(encoding='utf-8')
        count = sources[relative].count(original)
        if count != 1:
            result.append((name, count))
    return result


class B3BackendMutationTests(unittest.TestCase):
    def test_every_pattern_occurs_exactly_once(self):
        self.assertTrue(mutations.M)
        self.assertEqual([], misplaced(mutations.M, ROOT),
                         'update these patterns in Scripts/b3-backend-mutations.py to the current source, '
                         'and run the script on them')

    def test_absent_and_repeated_patterns_are_reported(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'Source.cs').write_text('once();\ntwice();\ntwice();\n', encoding='utf-8')
            table = [('present', 'Source.cs', 'once();', ''),
                     ('absent', 'Source.cs', 'never();', ''),
                     ('repeated', 'Source.cs', 'twice();', '')]
            self.assertEqual([('absent', 0), ('repeated', 2)], misplaced(table, root))

    def test_a_stale_pattern_in_the_real_table_is_reported(self):
        name, relative, original, mutated = mutations.M[0]
        table = [(name, relative, original + ' // no longer in the source', mutated)] + mutations.M[1:]
        self.assertEqual([(name, 0)], misplaced(table, ROOT))


if __name__ == '__main__':
    unittest.main()
