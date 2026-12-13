"""Both option inventories need their Driver unit tests, not a lit-only selector."""
from pathlib import Path
import shlex
import unittest


AUDITS = ('VerificationCacheOptionAuditTest', 'PersistentTranslationOptionClassesTest')


def selected_audits(workflow):
    selected = set()
    for line in workflow.replace('\\\n', ' ').splitlines():
        command = line.strip().removeprefix('run: ')
        if not command.startswith('dotnet test '):
            continue
        args = shlex.split(command, comments=True)
        if args[:2] != ['dotnet', 'test'] or 'Source/DafnyDriver.Test' not in args:
            continue
        if '--filter' not in args:
            selected.update(AUDITS)
            continue
        test_filter = args[args.index('--filter') + 1]
        for audit in AUDITS:
            if 'FullyQualifiedName~' + audit in test_filter.split('|'):
                selected.add(audit)
    return selected


class CacheOptionAuditWorkflowTests(unittest.TestCase):
    def test_both_driver_audits_run_in_review(self):
        workflow = Path(__file__).resolve().parents[1] / 'workflows' / 'review.yml'
        self.assertEqual(selected_audits(workflow.read_text()), set(AUDITS))

    def test_lit_registration_does_not_select_driver_tests(self):
        workflow = "dotnet test Source/IntegrationTests --filter '" + '|'.join(
            'FullyQualifiedName~' + audit for audit in AUDITS) + "'"
        self.assertEqual(selected_audits(workflow), set())

    def test_omitting_either_audit_is_detected(self):
        for audit in AUDITS:
            with self.subTest(audit=audit):
                workflow = 'dotnet test Source/DafnyDriver.Test --filter FullyQualifiedName~' + audit
                self.assertNotEqual(selected_audits(workflow), set(AUDITS))

    def test_multiline_and_inline_commands_are_recognized(self):
        test_filter = '|'.join('FullyQualifiedName~' + audit for audit in AUDITS)
        for workflow in ["dotnet test Source/DafnyDriver.Test \\\n    --filter '" + test_filter + "'", 'run: dotnet test Source/DafnyDriver.Test']:
            with self.subTest(workflow=workflow):
                self.assertEqual(selected_audits(workflow), set(AUDITS))


if __name__ == '__main__':
    unittest.main()
