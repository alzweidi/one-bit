import csv
import subprocess
import unittest
from fractions import Fraction

EXE = 'build/returns'
FULL = '031f7b9c8524aed6'

def run(*args):
    return subprocess.run([EXE, *map(str, args)], text=True, capture_output=True, check=True).stdout

def exact(table):
    return next(csv.DictReader(run('exact',table).splitlines()))

class ReturnTests(unittest.TestCase):
    def test_known_split_return(self):
        result=exact(FULL)
        self.assertEqual([int(result['d'+str(k)]) for k in range(1,5)], [20,22,20,2])
        self.assertEqual(Fraction(int(result['split3']),int(result['denom'])),Fraction(3,4096))

    def test_transport_is_not_a_split(self):
        result=exact('0123456789abcdef')
        self.assertEqual(int(result['d1']),64)
        self.assertEqual(int(result['split3']),0)

    def test_invalid_permutations(self):
        for bad in ('',FULL[:-1],FULL+'0',FULL[:-1]+'x','0'*16):
            with self.subTest(table=bad):
                self.assertNotEqual(subprocess.run([EXE,'exact',bad],capture_output=True).returncode,0)

    def test_even_size_boundary(self):
        for size in [4,5,7]:
            self.assertNotEqual(subprocess.run([EXE,'simulate',FULL,str(size),'1','726'],capture_output=True).returncode,0)
        for size in [6,8]:
            row=next(csv.DictReader(run('simulate',FULL,size,15,726).splitlines()))
            self.assertEqual(int(row['trials']),15)
            self.assertEqual(int(row['split2']),0)
