"""reject unexpected dependencies and check that corrupted rows fail."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / 'formal'
SOURCE = FORMAL / 'OneBit'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check_report(path):
    names = re.findall(r'^#print axioms (\S+)$', (FORMAL / 'Audit.lean').read_text(), re.M)
    report = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", path.read_text())
    violations = []
    for name, entries in report:
        extra = set(re.findall(r'[^,\s]+', entries)) - ALLOWED
        if extra:
            violations.append(f"{name} uses {', '.join(sorted(extra))}")
    if violations:
        raise SystemExit('\n'.join(violations))
    if [name for name, _ in report] != names or not names or len(names) != len(set(names)):
        raise SystemExit('incomplete or repeated axiom report')
    print(f'{len(names)} declarations checked against the standard axiom list')


def check_rows():
    witness = (SOURCE / 'Witness.lean').read_text()
    kernel = (SOURCE / 'Kernel.lean').read_text().split('\n', 1)[1]
    claim = '\nexample : OneBit.Table.Valid 0 1 := OneBit.Table.from_check 0 1 (by decide +kernel)\n'
    for field in (None, 'edges', 'pixels'):
        variant = witness
        if field:
            # change just the lowest bit of one table entry in the first row
            line = next(s for s in witness.splitlines() if s.startswith(f'def {field} :'))
            variant = witness.replace(line, line[:-1] + format(int(line[-1], 16) ^ 1, 'x'))
        with tempfile.TemporaryDirectory() as tmp:
            test = Path(tmp) / 'Trial.lean'
            test.write_text(variant + kernel + claim)
            run = subprocess.run(['lake', 'env', 'lean', str(test)], cwd=FORMAL,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if field is None:
            if run.returncode:
                raise SystemExit(run.stdout)
        elif run.returncode == 0 or 'is false' not in run.stdout or 'every 0 OneBit.Table.row 1' not in run.stdout:
            raise SystemExit(f'unexpected result for {field}\n{run.stdout[:800]}')
    print('kernel accepted the valid row and rejected both one-bit corruptions')


if __name__ == '__main__':
    check_report(Path(sys.argv[1]))
    if '--mutate' in sys.argv:
        check_rows()
