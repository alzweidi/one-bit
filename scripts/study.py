"""one bit's reproducible follow-up. no optional python dependencies."""
import argparse
import csv
import io
import statistics
import subprocess
from fractions import Fraction
from pathlib import Path

from factor import factors
from linear_census import report

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'results'
FULL = '031f7b9c8524aed6'
LINEAR = '0ed3b56879a4c21f'
SHORT = '0fd3b57869a4c21e'


def command(binary, *args):
    return subprocess.run([ROOT/'build'/binary, *map(str, args)], cwd=ROOT,
                          check=True, text=True, capture_output=True).stdout


def csv_text(rows):
    f = io.StringIO()
    writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    return f.getvalue()


def survey():
    table = command('returns', 'survey', FULL)
    rows = list(csv.DictReader(io.StringIO(table)))
    assert len(rows) == len({r['table'] for r in rows}) == 576
    assert {tuple(int(r['d'+str(i)]) for i in range(1,5)) for r in rows} == {(20,22,20,2)}
    for r in rows:
        value = Fraction(int(r['split3']), int(r['denom']))
        assert value == factors(r['table']), r['table']
        assert sum(int(r[d]) for d in 'nw n ne w centre e sw s se'.split()) == int(r['split3'])
    rates = [int(r['split3']) for r in rows]
    print(f'Agreed on {len(rows)} tables, {len(set(rates))} distinct probabilities, {rates.count(0)} zeros.')
    lo = rows[rates.index(min(rates))]
    hi = rows[rates.index(max(rates))]
    cases = [('lowest',lo['table']),('full',FULL),('highest',hi['table']),
             ('short', SHORT), ('linear', LINEAR)]
    result = []
    for label, rule in cases:
        exact = factors(rule)
        for n in [6, 8]:
            trials = 2_000_000
            seed = 418000 + n
            data = command('returns', 'simulate',rule,n,trials,seed)
            row = next(csv.DictReader(io.StringIO(data)))
            assert int(row['split2']) == 0
            observed = int(row['split3'])
            p = float(exact)
            sigma = (trials*p*(1-p))**0.5
            assert abs(observed-trials*p) <= 6*sigma, (rule, observed, exact)
            result.append(dict(case=label, **row, exact_probability=str(exact),
                               expected=f'{trials*p:.3f}',std_dev=f'{sigma:.3f}'))
            print(label,n,'observed',observed,'expected',trials*p)
    return {'wiring.csv':table, 'simulation.csv':csv_text(result)}


def comparison():
    rows = []
    for seed in range(70001,70017):
        for mode in ['linear','short']:
            for span in ([64,65] if seed==70001 else [64]):
                line=command('control',mode,seed,span)
                name,num,width,total,unique,targets = line.strip().split(',')
                assert (name,int(num),int(width))==(mode,seed,span)
                assert int(total) == 3072*span
                if span==64 or mode=='linear':
                    assert int(unique)==196608
                rows.append(dict(rule=mode, seed=seed, first_age=65,last_age=64+span,
                                 edits=total, full_states=unique, targets=targets))
    for name in ('linear','short'):
        hits=[int(r['targets']) for r in rows if r['rule']==name and r['last_age']==128]
        print(name,min(hits),statistics.mean(hits),max(hits))
    return {'control.csv': csv_text(rows)}


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='Compare to committed data without writing')
    args=parser.parse_args()
    data=survey()
    data.update(comparison())
    data['linear.csv']='\n'.join(report())+'\n'
    data['family.txt']=command('family')
    print(data['family.txt'].strip())
    OUT.mkdir(exist_ok=True)
    for filename,content in data.items():
        target=OUT/filename
        if args.check:
            if target.read_bytes()!=content.encode():
                raise SystemExit(f'Data changed for {filename}')
        else:
            target.write_text(content)
    print('All recorded files match.' if args.check else 'Wrote results/')

if __name__=='__main__':
    main()
