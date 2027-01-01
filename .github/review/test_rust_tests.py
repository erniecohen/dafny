"""Check the list of tests whose Rust output must match (issue 1126)."""
from pathlib import Path
import re
import tempfile
import unittest

LIT = Path(__file__).parents[2] / 'Source/IntegrationTests/TestFiles/LitTests/LitTest'


def problems(root):
    """Say what is wrong with root's rust-tests.txt."""
    lines = (root / 'rust-tests.txt').read_text(encoding='utf-8').splitlines()
    names = [line for line in lines if not line.startswith('#')]
    result = []
    if names != sorted(set(names)):
        result.append('the list is not sorted, or names a test twice')
    for name in names:
        path = root / name
        if not name.endswith('.dfy') or not path.is_file():
            result.append(f'{name}: no such test')
            continue
        text = path.read_text(encoding='utf-8-sig')
        runs = [run for run in re.findall(r'^\s*//\s*RUN:(.*)$', text, re.M) if '%testDafnyForEachCompiler' in run]
        if any('--relax-definite-assignment' in run for run in runs):
            result.append(f'{name}: --relax-definite-assignment does not work with Rust')
        filters = [re.search(r'--compilers[ =](\S+)', run) for run in runs]
        if not any(found is None or 'rs' in found[1].split(',') for found in filters):
            result.append(f'{name}: no %testDafnyForEachCompiler command runs Rust')
    return result


class RustTestsTests(unittest.TestCase):
    def test_list(self):
        self.assertEqual(problems(LIT), [])

    def test_problems_are_found(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, run in [('good', '%testDafnyForEachCompiler "%s"'),
                              ('named', '%testDafnyForEachCompiler --compilers cs,rs "%s"'),
                              ('other', '%testDafnyForEachCompiler --compilers cs,java "%s"'),
                              ('relaxed', '%testDafnyForEachCompiler "%s" -- --relax-definite-assignment'),
                              ('verify', '%verify "%s"')]:
                (root / f'{name}.dfy').write_text(f'// RUN: {run}\n')
            for names, expected in [(['good', 'named'], ''), (['named', 'good'], 'sorted'), (['good', 'good'], 'twice'),
                                    (['none'], 'no such test'), (['other'], 'runs Rust'), (['verify'], 'runs Rust'),
                                    (['relaxed'], 'does not work')]:
                with self.subTest(names=names):
                    (root / 'rust-tests.txt').write_text('# Comment\n' + ''.join(f'{name}.dfy\n' for name in names))
                    found = problems(root)
                    self.assertEqual(len(found), 1 if expected else 0, found)
                    self.assertIn(expected, ''.join(found))


if __name__ == '__main__':
    unittest.main()
