"""check minimum edit budgets by literal set addition on small instances."""
import random
import subprocess
import unittest


def add_until_full(n, masks):
    reached = {0}
    counts = [1]
    while True:
        reached |= {a ^ b for a in reached for b in masks}
        if len(reached) == counts[-1]:
            return counts
        counts.append(len(reached))


class BudgetTests(unittest.TestCase):
    def test_every_shell_including_duplicate_and_dependent_inputs(self):
        rng = random.Random(77)
        for n in range(1,10):
            for masks in [[0], [1 << j for j in range(n)],
                          rng.choices(range(1<<n), k=n*2) + [1,1,0]]:
                cmd = ['build/budgets', str(n)]
                out = subprocess.check_output(cmd,input=' '.join(map(str,masks)),text=True)
                self.assertEqual(list(map(int,out.split())),add_until_full(n,masks))

    def test_invalid_width_and_out_of_bounds(self):
        for n, values in [(0,'0'),(25,'0'),(4,'16'),(3,'-1'),(2,'2x')]:
            run = subprocess.run(['build/budgets',str(n)],input=values,text=True,capture_output=True)
            self.assertNotEqual(run.returncode,0)
