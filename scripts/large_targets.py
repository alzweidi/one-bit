"""recreate exact coverage of nested patches and one extended 20-bit search."""
import argparse
import csv
import io
import statistics
import subprocess
import tempfile
from array import array
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'results/large-targets.csv'
PROGRAM = ROOT / 'build/large_targets'
PATCHES = [(4, 4), (4, 5), (5, 5), (6, 6), (8, 8)]
SEEDS = range(91001, 91017)


def record(seed, span):
    data = subprocess.check_output([PROGRAM, str(seed), str(span)], text=True)
    row, = csv.DictReader(io.StringIO(data))
    counts = [int(row[f'distinct_{w}x{h}']) for w, h in PATCHES]
    if [int(row[k]) for k in ('seed', 'first_age', 'last_age', 'edits')] != [
            seed, 33, 32 + span, span * 3072]:
        raise ValueError('Unexpected search window')
    if counts != sorted(counts) or not all(0 < n <= min(3072 * span, 2 ** (w * h))
                                           for n, (w, h) in zip(counts, PATCHES)):
        raise ValueError('Impossible coverage of nested patches')
    if bool(row['complete_4x5_age']) != (counts[1] == 2**20):
        raise ValueError('Unexpected 4x5 completion')
    return row


def natural_order(key):
    """move the leftmost column of the pilot's 4x5 word into row order."""
    target = 0
    for row in range(5):
        left = (key >> (4 - row)) & 1
        right = (key >> (17 - 3 * row)) & 7
        target = 16 * target + 8 * left + right
    return target


def pilot_check(index_path):
    """confirm the 20-bit result with vector C, using the pilot's different bit order."""
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / 'check20'
        records = Path(directory) / 'targets'
        subprocess.run(['clang', '-O3', '-mcpu=native', '-fblocks', '-DVECTOR', '-DAGE=33',
                        '-DLEN=5818', ROOT/'archive/pilot/triple.c', '-o', exe], check=True)
        subprocess.run([exe, '91001', records], check=True)
        # the pilot's top 20 bits are the inner three columns, then the left column.
        # read one age at a time. a permutation of bits cannot change distinct counts.
        seen = bytearray(1 << 20)
        first = array('I', [0xffffffff]) * len(seen)
        missing = len(seen)
        last = None
        with records.open('rb') as stream:
            for age in range(33, 5851):
                batch = array('I')
                batch.fromfile(stream, 3072)
                for site, word in enumerate(batch):
                    key = word >> 5
                    if not seen[key]:
                        seen[key] = 1
                        missing -= 1
                        target = natural_order(key)
                        first[target] = (age - 33) * 3072 + site
                        last = age, site, target
                if age in (5849, 5850):
                    print(f'Vector C age {age}, {missing} missing')
                if age == 5849 and missing != 1:
                    raise SystemExit('Wrong missing count before completion')
        if missing or last is None or last[0] != 5850:
            raise SystemExit('Pilot disagrees on first completion age')
        if index_path is not None:
            if index_path.read_bytes() != first.tobytes():
                raise SystemExit('First witness mismatch')
            print('All 1,048,576 first witnesses agree with vector C.')
        age, site, target = last
        sites = [(x, y) for y in range(64) for x in range(64)
                 if not (16 <= x < 48 and 16 <= y < 48)]
        print(f'Last 4x5 drawing {target:05X} at {sites[site]}, age {age}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Compare to the recorded results')
    parser.add_argument('--pilot', action='store_true', help='Only run the vector C cross-check')
    parser.add_argument('--index', type=Path, help='Compare a --full-index file with the pilot')
    args = parser.parse_args()
    if args.index and not args.pilot:
        parser.error('--index needs --pilot')
    if args.pilot and args.check:
        parser.error('Use --pilot and --check separately')
    if args.pilot:
        pilot_check(args.index)
        return
    rows = [record(seed, 352) for seed in SEEDS]
    for w, h in PATCHES:
        counts = [int(r[f'distinct_{w}x{h}']) for r in rows]
        mean = statistics.mean(counts)
        print(f'{w}x{h}: {min(counts)} to {max(counts)}, mean {mean}, '
              f'{mean * 100 / 2**(w*h):.6g}%')
    early = sum(int(r['duplicate_8x8_ages_33_64']) for r in rows)
    total = sum(int(r['edits']) - int(r['distinct_8x8']) for r in rows)
    print(f'{early} of {total} repeated 8x8 pictures occur within ages 33–64.')
    print('Extending the first seed to age 6176…', flush=True)
    longer = record(SEEDS[0], 6144)
    rows.append(longer)
    print(f"4x5 complete at age {longer['complete_4x5_age'] or 'unreached'}.")
    content = io.StringIO()
    writer = csv.DictWriter(content, fieldnames=list(rows[0]), lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    data = content.getvalue().encode()
    if args.check:
        if OUT.read_bytes() != data:
            raise SystemExit('Different large-target results')
        print('All large-target results match.')
    else:
        OUT.write_bytes(data)


if __name__ == '__main__':
    main()
