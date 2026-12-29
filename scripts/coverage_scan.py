"""measure the live native solver on 256 unseen seeds, with a fixed order."""
import argparse
import csv
import io
import statistics
import subprocess
from array import array
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MISSING = 0xffffffff
SITES = 3072
AGE = 33
WINDOWS = (64, 128, 192, 256, 352)
SIZE = 65536


def counts_at(first, sites, windows):
    last = max(first)
    if any(i != MISSING and not 0 <= i < sites * windows[-1] for i in first):
        raise ValueError("Out-of-range witness")
    missing = [sum(i >= sites * span for i in first) for span in windows]
    complete = None if last == MISSING else last // sites + 1
    return missing, complete


def measure(seed):
    data = subprocess.check_output([ROOT / 'build/solve', str(seed)])
    if len(data) != 8 + 8 * SIZE:
        raise ValueError("Truncated output")
    ns = int.from_bytes(data[:8], 'little')
    first = array('I', data[8:8+4*SIZE])
    hits = array('I', data[8+4*SIZE:])
    if sum(hits) != WINDOWS[-1]*SITES or any((i == MISSING) != (n == 0)
                                            for i,n in zip(first, hits)):
        raise ValueError("Index disagrees with multiplicities")
    missing, span = counts_at(first, SITES, WINDOWS)
    return [seed, *missing, AGE+span-1 if span else ''], ns


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--check', action='store_true', help='Check deterministic counts only')
    check = args.parse_args().check
    rows, times = [], []
    for seed in range(80001, 80257):
        row, duration = measure(seed)
        rows.append(row)
        times.append(duration)
    for col, w in enumerate(WINDOWS, 1):
        observed = statistics.mean(row[col] for row in rows)
        expected = SIZE*(1-1/SIZE)**(SITES*w)
        print(f'{w} ages, mean missing {observed:.4f}, independent prediction {expected:.4f}')
    print('Incomplete seeds', [(r[0], r[-2]) for r in rows if not r[-1]])
    print('Median search time in ms', statistics.median(times)/1e6)
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator='\n')
    writer.writerow(['seed', *[f'missing_{w}' for w in WINDOWS], 'first_complete_age'])
    writer.writerows(rows)
    out = ROOT/'results/coverage.csv'
    if check:
        if out.read_bytes() != buf.getvalue().encode():
            raise SystemExit('Coverage scan changed')
        print('All 256 coverage records match.')
    else:
        out.write_text(buf.getvalue())
        with (ROOT/'results/timing.csv').open('w', newline='') as stream:
            writer = csv.writer(stream, lineterminator='\n')
            writer.writerow(['seed', 'native_search_ns'])
            writer.writerows(zip(range(80001, 80257), times))


if __name__ == '__main__':
    main()
