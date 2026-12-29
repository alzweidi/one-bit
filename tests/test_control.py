import subprocess
import unittest
from pathlib import Path

class ControlTests(unittest.TestCase):
    def test_window_boundary(self):
        # a 64-tick separation collapses for the linear rule. shorter gaps cannot.
        for span in [63,64,65]:
            row = subprocess.check_output(['build/control','linear','70001',str(span)], text=True)
            counts = list(map(int, row.strip().split(',')[2:]))
            self.assertEqual(counts[:3], [span,span*3072,min(span,64)*3072])
            self.assertGreater(counts[3],1)

    def test_crosscheck_assembly(self):
        # compare outputs in the intersection with the apple silicon search.
        import tempfile
        from array import array
        from pilot_oracle import UNPACK
        with tempfile.TemporaryDirectory() as td:
            arm=Path(td)/'arm.bin'
            rows=Path(td)/'rows.bin'
            subprocess.run(['build/triple','70001',arm],check=True,capture_output=True)
            subprocess.run(['build/control','short','70001','64',rows],check=True,capture_output=True)
            records=array('I',arm.read_bytes())[32*3072:96*3072]
            expect=array('H',(UNPACK[((x>>13)<<4)|((x>>6)&15)] for x in records))
            self.assertEqual(len(expect),196608)
            self.assertTrue(rows.read_bytes()==expect.tobytes(), 'at least one 4x4 output differs')

    def test_hand_assembly_all_lanes_and_times(self):
        # compare every output with the pilot, including the wrap seams.
        import tempfile
        from array import array
        from pilot_oracle import UNPACK
        with tempfile.TemporaryDirectory() as td:
            arm=Path(td)/'pilot.bin'
            subprocess.run(['build/triple','90031',arm],check=True,capture_output=True)
            expect=array('H',(UNPACK[((x>>13)<<4)|((x>>6)&15)] for x in array('I',arm.read_bytes())))
            packed=subprocess.check_output(['build/solve','90031','--raw'])
            self.assertEqual(len(packed),1081344*2)
            self.assertTrue(packed==expect.tobytes(), 'NEON output differs from the pilot')

    def test_missing_patterns_first_appear_after_the_live_window(self):
        # compiler vector C enumerates 33..512, independent of the neon kernel.
        import tempfile
        from array import array
        from pilot_oracle import index_outputs
        from test_demo import replay
        from demo.server import solve, MISSING
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'long.bin'
            for seed, target, expected in [(80015,0xd5f7,1164617), (80148,0xcfad,1142802)]:
                first, counts, _ = solve(seed)
                self.assertEqual((first[target], counts[target], counts.count(0)), (MISSING,0,1))
                subprocess.run(['build/extension',str(seed),path], check=True, capture_output=True)
                raw = array('I',path.read_bytes())
                self.assertEqual(len(raw),480*3072)
                witness, _ = index_outputs(raw)
                self.assertEqual(witness[target], expected)
                self.assertEqual(replay(seed,expected), target)
