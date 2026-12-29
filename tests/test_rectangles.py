"""test the closed-form rank against the physical map, including edge alignments."""
import unittest
from scripts.rectangles import dimension, finite_rank, rank_trace, constraints


class Rectangles(unittest.TestCase):
    def test_small_tori_against_exact_elimination(self):
        # every placement parity, both phases, all rectangles with room to wrap.
        total = 0
        for n in (4, 6, 8, 10):
            for w in range(1, n - 1):
                for h in range(1, n - 1):
                    for x in (0, n-1):
                        for y in (0, n-1):
                            for first in (0,1):
                                last = min(w,h)+3
                                ranks = rank_trace(n,w,h,x,y,first,last)
                                prediction = [finite_rank(w,h,x,y,first,t)
                                              for t in range(last+1)]
                                self.assertEqual(ranks, prediction, (n,w,h,x,y,first))
                                self.assertEqual(ranks[-2:], [dimension(w,h,x,y)]*2)
                                self.assertEqual(w*h - len(constraints(w,h,x,y)), ranks[-1])
                                total += 1
        self.assertEqual(total, 960)

    def test_boundary_timing_and_alignment(self):
        self.assertEqual([finite_rank(4,4,0,0,0,t) for t in range(6)],
                         [0,0,8,8,12,12])
        self.assertEqual([finite_rank(4,4,0,0,1,t) for t in range(5)],
                         [0,8,8,12,12])
        self.assertEqual(dimension(4,4,1,0),11)
        self.assertEqual(dimension(4,4,1,1),12)
        self.assertEqual(dimension(5,5),17)
        self.assertEqual(dimension(32,32),544)
        self.assertEqual(dimension(10**6,10**6),500001000000)
        self.assertEqual(set(constraints(4,4)), {0x6600,0x0066,0x0cc0,0x0330})

    def test_invalid_cases(self):
        for bad in (0,-1):
            with self.assertRaises(ValueError):
                dimension(bad,2)
        with self.assertRaises(ValueError):
            finite_rank(4,4,0,0,1,-1)
        for n in (4,5):
            with self.assertRaises(ValueError):
                rank_trace(n,3,2,0,0,1,3)

    def test_exact_early_cutoff_and_long_rectangle(self):
        # the shorter side plus two is sometimes necessary, even away from a seam.
        self.assertEqual(rank_trace(10,4,8,0,0,0,7),[0,0,12,12,20,20,22,22])
        self.assertEqual(rank_trace(10,4,8,0,0,1,7),[0,12,12,20,20,22,22,22])
        # the actual demo's no-edit square. check every deadline up to saturation.
        self.assertEqual(rank_trace(64,32,32,16,16,1,34),
                         [finite_rank(32,32,16,16,1,k) for k in range(35)])
