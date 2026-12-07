import argparse
from collections import Counter
from contextlib import redirect_stdout
import io
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

from native_mutation_plan import plan
from native_test_shards import (ALL_WIDTHS, CATALOG, WidthShard, module_width,
                                parse_widths, source_hash, source_members)

ROOT = Path(__file__).resolve().parents[2]
MUTANTS = {'bits': 32, 'bridges': 103, 'division': 306, 'multiplication': 32,
           'order': 25, 'population': 96, 'rotations': 77, 'shifts': 149,
           'signed-shifts': 108, 'signed': 80, 'subtraction': 20, 'views': 184}


class NativeWidthShardTests(unittest.TestCase):
    def test_width_arguments(self):
        self.assertEqual(parse_widths('8,16'), (8, 16))
        self.assertEqual(parse_widths('64'), (64,))
        for value in ('', '7', '8,8', '8,', '0,64', 'eight'):
            with self.subTest(value=value), self.assertRaises(argparse.ArgumentTypeError):
                parse_widths(value)

    def test_shared_support_and_named_width_owners(self):
        for module in ('IntegerBitwiseNativeRotationsArithmetic', 'IntegerBitwise',
                       'IntegerBitwiseNativeShifts4', 'IntegerBitwiseNativeShifts7'):
            self.assertEqual(module_width(module), 8)
        for width in ALL_WIDTHS:
            self.assertEqual(module_width(f'Std.Arithmetic.IntegerBitwiseNativeShifts{width}.Plus'), width)
            self.assertEqual(module_width(width), width)

    def test_declaration_indices_are_not_native_widths(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'clients.dfy'
            path.write_text('import T16 = Std.Arithmetic.IntegerBitwiseNativeViews64\n'
                            'lemma False16() { T16.WordRoundTrip(0); assert false; }\n')
            self.assertEqual(source_members(path)[0][:2], ('False16', 64))

    def test_indexed_witness_prefix_does_not_select_other_widths(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'clients.dfy'
            path.write_text('import C1 = Std.Arithmetic.IntegerBitwiseNativeDivision8\n'
                            'import C10 = Std.Arithmetic.IntegerBitwiseNativeDivision16\n'
                            'lemma Witness1() { C1.Divide(1,1); }\n'
                            'lemma Witness10() { C10.Divide(1,1); }\n')
            shard = WidthShard('issue193-native-division', (8,), tmp)
            shard.catalog = {'case': {'source_hash': source_hash(path),
                                      'counts': {'8': {'Passed': 1}, '16': {'Passed': 1}}}}
            options, _ = shard.prepare('case', path, [], [])
            self.assertIn('/proc:*Witness1*', options)
            self.assertIn('/noProc:*Witness10*', options)
            path.write_text(path.read_text()+
                            'import C100 = Std.Arithmetic.IntegerBitwiseNativeDivision8\n'
                            'lemma Witness100() { C100.Divide(1,1); }\n')
            shard.catalog['case']['source_hash'] = source_hash(path)
            with self.assertRaisesRegex(AssertionError, 'ambiguous control-name prefixes'):
                shard.prepare('case', path, [], [])

    def test_missing_extra_and_changed_input_checks_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'clients.dfy'
            path.write_text('lemma Client16() {}\n')
            shard = WidthShard('issue193-native-bits', (16,), tmp)
            shard.catalog = {'case': {'source_hash': source_hash(path), 'counts': {'16': {'Passed': 1}}}}
            with self.assertRaisesRegex(AssertionError, 'missing scope catalog entry'):
                shard.prepare('legacy-unknown', path, [], [])
            self.assertEqual(shard.expected('case', 1), 1)
            with self.assertRaises(AssertionError):
                shard.expected('case', 2)
            options, errors = shard.prepare('case', path, [], [])
            self.assertIn('/proc:*Client16*', options)
            row = {'TestResult.DisplayName': 'Client16 (correctness)', 'TestResult.Outcome': 'Passed'}
            shard.record('case', path, [row])
            for rows in ([], [row, row], [dict(row, **{'TestResult.Outcome': 'Failed'})]):
                with self.assertRaises(AssertionError):
                    shard.record('case', path, rows)
            path.write_text('lemma Client16() { assert false; }\n')
            with self.assertRaisesRegex(AssertionError, 'catalog needs updating'):
                shard.prepare('case', path, [], [])

    def test_catalog_partitions_every_original_scope(self):
        catalog = json.loads(CATALOG.read_text())
        self.assertEqual(set(catalog), {'issue193-native-'+family for family in MUTANTS})
        for driver, cases in catalog.items():
            self.assertTrue(cases, driver)
            for name, entry in cases.items():
                self.assertEqual(set(entry['counts']), {'8', '16', '32', '64'}, (driver, name))
                self.assertEqual(len(entry['source_hash']), 64)
                total = sum(sum(c.values()) for c in entry['counts'].values())
                self.assertGreater(total, 0)

    def test_audit_rejects_missing_and_duplicate_shards(self):
        spec = importlib.util.spec_from_file_location('native_audit', Path(__file__).with_name('native-test-shards.py'))
        audit = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(audit)
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            original, shard = Path(tmp)/'original', Path(tmp)/'shard'
            original.mkdir()
            shard.mkdir()
            report = 'TestResult.DisplayName,TestResult.Outcome\nClient8 (correctness),Passed\n'
            (original/'legacy-clients.csv').write_text(report)
            with self.assertRaises(AssertionError):
                audit.compare(original, [shard])
            (shard/'legacy-clients.csv').write_text(report)
            audit.compare(original, [shard])
            with self.assertRaises(AssertionError):
                audit.compare(original, [shard, shard])
            with self.assertRaises(AssertionError):
                audit.compare(Path(tmp)/'absent', [shard])

    def test_mutant_site_input_and_options_partition(self):
        # Planning runs no verifier and establishes no mutation kill. It catches
        # skipped, duplicated, or changed mutation inputs across the width split.
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            for family, count in MUTANTS.items():
                with self.subTest(family=family):
                    before = plan(ROOT, family, None, Path(tmp)/family/'all')
                    self.assertEqual(sum(before.values()), count)
                    after = Counter()
                    for width in ALL_WIDTHS:
                        after.update(plan(ROOT, family, width, Path(tmp)/family/str(width)))
                    self.assertEqual(before, after)
