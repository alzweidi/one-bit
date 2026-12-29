"""exercise the saved lean report without requiring a local toolchain."""

import contextlib
import io
import tempfile
import unittest
from pathlib import Path

from scripts.check_proofs import FORMAL, check_report


class AxiomReport(unittest.TestCase):
    def setUp(self):
        self.report = (FORMAL / 'axioms.txt').read_text().splitlines()
        self.main = next(i for i, line in enumerate(self.report)
                         if line.startswith("'OneBit.Reach.main' "))

    def check(self, rows):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'report'
            path.write_text('\n'.join(rows) + '\n')
            with contextlib.redirect_stdout(io.StringIO()):
                check_report(path)

    def test_complete_and_weaker(self):
        self.check(self.report)
        for statement in ('depends on axioms: [propext]', 'does not depend on any axioms'):
            trial = self.report.copy()
            trial[self.main] = f"'OneBit.Reach.main' {statement}"
            self.check(trial)

    def test_unexpected_assumption(self):
        for assumption in ('OneBit.Closure.certificate._native.native_decide.ax_1_1',
                           'sorryAx', 'unverified'):
            trial = self.report.copy()
            trial[self.main] = f"'OneBit.Reach.main' depends on axioms: [propext, {assumption}]"
            with self.assertRaisesRegex(SystemExit, 'OneBit.Reach.main uses '):
                self.check(trial)

    def test_omitted_or_repeated(self):
        for rows in [self.report[:-1], self.report + self.report[-1:],
                     self.report[1:2] + self.report[1:]]:
            with self.assertRaisesRegex(SystemExit, 'incomplete or repeated'):
                self.check(rows)
