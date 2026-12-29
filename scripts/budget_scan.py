"""exact linear edit budgets for the mac board and the eventual dyadic mask sets."""
import argparse
import csv
import io
import subprocess
from pathlib import Path

from independent_check import stable_masks
from rectangles import dimension, constraints

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'results/edit-budgets.csv'


def direct64(w, h):
    x0,y0 = 32-w//2,32-h//2
    g = [0]*4096
    for j in range(w*h):
        y,x = divmod(j,w)
        g[(y0+y)*64+x0+x] = 1 << (w*h-1-j)
    sites = [i for i in range(4096) if not (16 <= i%64 < 48 and 16 <= i//64 < 48)]
    result = set()
    for t in range(1,65):
        for y in range(t%2,64,2):
            for x in range(t%2,64,2):
                a,b = y*64+x,y*64+(x+1)%64
                c,d = (a+64)%4096,(b+64)%4096
                v = g[a]^g[b]^g[c]^g[d]
                for i in (a,b,c,d):
                    g[i] ^= v
        result.update(g[i] for i in sites)
    return result


def compress(masks):
    # record pivot bit locations, then project onto just those coordinates.
    # this is injective on the whole span by the triangular pivot property.
    rows = {}
    for x in sorted(masks):
        while x:
            i = x.bit_length()-1
            if i not in rows:
                rows[i] = x
                break
            x ^= rows[i]
    return len(rows), {sum(((x >> i) & 1) << j for j, i in enumerate(sorted(rows)))
                       for x in masks}


def run(w,h,masks):
    checks = constraints(w,h,-(w//2),-(h//2))
    if any((mask & check).bit_count()%2 for mask in masks for check in checks):
        raise ValueError('Broken invariant')
    r, packed = compress(masks)
    if len(masks) != len(packed) or r != dimension(w,h,-(w//2),-(h//2)):
        raise ValueError('Rank disagreement')
    output = subprocess.check_output([ROOT/'build/budgets', str(r)],
                                     input=' '.join(map(str,sorted(packed))), text=True)
    counts = list(map(int,output.split()))
    if counts[:2] != [1,len(masks)] or counts[-1] != 2**r:
        raise ValueError('Incorrect sumset limits')
    # every parity check has a distinct leading (top-left) pixel. knowing
    # all other pixels recovers these in reverse raster order.
    free = ((1 << (w*h)) - 1) ^ sum(1 << (q.bit_length()-1) for q in checks)
    source = f'{w*h} {r} {free}\n' + ' '.join(map(str, sorted(masks)))
    raw = subprocess.check_output([ROOT/'build/check_budgets'], input=source, text=True)
    if list(map(int, raw.split())) != [counts[2], counts[-1]] or len(counts)>4:
        raise ValueError('Direct sumset and transform disagree')
    return r, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = io.StringIO()
    writer = csv.writer(data,lineterminator='\n')
    writer.writerow(['width','height','board','rank','max_edits','reachable','new'])
    for w,h in ((4,4),(4,5),(5,5),(5,6),(6,6)):
        for name,masks in [('64',direct64(w,h)),('stable',stable_masks(w,h))]:
            rank,counts = run(w,h,masks)
            print(w,h,name,rank,counts,flush=True)
            for k,value in enumerate(counts):
                writer.writerow([w,h,name,rank,k,value,value-(counts[k-1] if k else 0)])
    if args.check:
        if OUT.read_text() != data.getvalue():
            raise SystemExit('Edit budgets changed')
    else:
        OUT.write_text(data.getvalue())


if __name__ == '__main__':
    main()
