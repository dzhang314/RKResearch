#!/usr/bin/env python3
"""Run independently frozen periodic trajectories and chaotic observable ensembles."""
from pathlib import Path
import sys,json,subprocess,gzip,os
from concurrent.futures import ProcessPoolExecutor,as_completed
from prepare import BASE,Q,decimal
D=json.loads((BASE/'design.json').read_text());M=json.loads((BASE/'methods.json').read_text())
def jobs(kind):
    ans=[]
    if kind in ('periodic','all'):
        for sp in D['periodic']:
            for n in sp['stepsPerPeriod']:
                h=decimal(sp['exactDyadicSteps'][str(n)],64);m=sp['code']
                ans.append((f'P-{m}-{n}-64',['periodic','64','tables-64.txt',str(m),h,str(n),'-1']))
            for name in ('Classical RK4','Three-eighths RK4','rational-relative-L2','Dormand-Prince 5','Dormand-Prince 65 (6)','Verner 8'):
                n=128;h=decimal(sp['exactDyadicSteps'][str(n)],64);i=M[name]['index']
                ans.append((f'P-{sp["code"]}-{n}-113-{i}',['periodic','113','tables-113.txt',str(sp['code']),h,str(n),str(i)]))
    if kind in ('chaotic','reference','all'):
        for sp in D['chaotic']:
            seedfile=f'seeds-{sp["code"]}.txt';p=BASE/seedfile
            p.write_text(str(len(sp['seeds']))+'\n'+'\n'.join(' '.join(decimal(x,64)for x in y)for y in sp['seeds'])+'\n')
            opts=([]if kind=='reference'else[(h,0)for h in sp['hs']])+[(h,i+1)for i,h in enumerate(sp['referenceHs'])]
            for h,ref in opts:
                m=sp['code'];key=f'C-{m}-{h.replace("/","_")}-{ref}'
                arg=['chaotic','tables-64.txt',str(m),decimal(h,64),str(sp['burn']),str(sp['sampleTime']),str(sp['block']),
                   decimal(sp['observationInterval'],64),seedfile,str(ref),'-1']
                ans.append((key,arg))
    return ans
def one(x):
    key,arg=x;p=BASE/'cache'/f'{key}.tsv';tmp=p.with_suffix('.tmp')
    if p.exists():return key,'cached'
    p.parent.mkdir(exist_ok=True)
    with tmp.open('w')as f:
        subprocess.run([str(BASE/'solver'),*arg],cwd=BASE,stdout=f,check=True)
    tmp.rename(p)
    return key,p.stat().st_size
def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('type',choices=['periodic','chaotic','reference','all','gather']);p.add_argument('--workers',type=int,default=2);a=p.parse_args()
    if a.type=='gather':
        for kind in ('periodic','chaotic'):
            J=jobs(kind);rows={}
            for key,arg in J:
                path=BASE/'cache'/f'{key}.tsv';r=path.read_text().splitlines()
                rows[key]=[s.split('\t')for s in r if not s.startswith('S\t')]
            with gzip.GzipFile(BASE/f'{kind}.json.gz','wb',mtime=0)as f:f.write(json.dumps(rows,separators=(',',':'),allow_nan=False).encode())
    else:
        with ProcessPoolExecutor(max_workers=a.workers)as pool:
            fs={pool.submit(one,j):j for j in jobs(a.type)}
            for f in as_completed(fs):print(*f.result(),flush=True)
if __name__=='__main__':main()
