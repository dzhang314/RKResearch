#!/usr/bin/env python3
"""Existing polynomial true-flow cache and global principal-error operator reused
for the eight order-four tableaux. Compare against separately integrated steps.
"""
from pathlib import Path
import os,sys,json,gzip,ast,math,statistics as st
from collections import defaultdict
from itertools import combinations
import numpy as np
B=Path(__file__).resolve().parent
BASE=Path(os.environ.get('RK_TRAJECTORY',str(B.parents[1]/'rk-accuracy-benchmark-lane'))).resolve()
GDIR=Path(os.environ.get('RK_GLOBAL_GEOMETRY',str(B.parent/'global-geometry'))).resolve()
sys.path.insert(0,str(BASE));sys.path.insert(0,str(GDIR))
from global_jet import compute,read_case,polynomial_rows
from hierarchy import trees
import problems as P
from fractions import Fraction as F
D=json.loads((B/'tables.json').read_text());R0=np.array([[float(F(x))for x in r['residuals']]for r in D['methods'].values()])
NAMES=list(D['methods']);TREE=[ast.literal_eval(t)for t in D['tree_order']]
assert list(trees(5))==TREE
OBS=json.load(gzip.open(B/'trajectory-results.json.gz','rt'))
def main():
    results={}
    for sp in P.specs:
        if sp['key'] not in OBS:continue
        rows=polynomial_rows(sp,P)
        if rows is None:continue
        ts,x=read_case(BASE,sp);sc=np.array([float(F(s))for s in sp.get('scale',[1]*sp['dim'])])
        rec={}
        for T in sp['times']:
            # Independently replay interpolation derivatives, quadrature
            # and variational ODE tolerances, as the prior global-geometry packet.
            A,na=compute(rows,ts,x,T,[4],deriv=3,quad=4,tol=1e-10)
            B0,nb=compute(rows,ts,x,T,[4],deriv=4,quad=8,tol=1e-12)
            a=A[4]/sc[:,None];b=B0[4]/sc[:,None]
            pred=np.linalg.norm(b@R0.T,axis=0)/math.sqrt(len(sc))
            pred0=np.linalg.norm(a@R0.T,axis=0)/math.sqrt(len(sc))
            gap=float(np.linalg.norm(a-b)/max(1e-300,np.linalg.norm(b)))
            rec[str(T)]={'operatorGap':gap,'principal':dict(zip(NAMES,map(float,pred))),
                         'scoreGap':dict(zip(NAMES,map(float,abs(pred-pred0))))}
        results[sp['key']]=rec;print(sp['key'],'max operator replay gap',max(z['operatorGap']for z in rec.values()),flush=True)
    report={}
    for div in (1,2):
        dirs=defaultdict(list);mag=defaultdict(list);ties=0
        for sp in P.specs:
            if sp['key'] not in results:continue
            z=results[sp['key']];model=sp['model'];h=float(F(sp['base_h']))/div
            for T in sp['times']:
                q=z[str(T)]['principal'];actual={r['method']:r['truncFinal']for r in OBS[sp['key']]['rows']if r['horizon']==T and r['div']==div}
                for n in q:
                    if q[n]>0 and actual.get(n,0)>0:mag[model].append(abs(math.log2(h**4*q[n]/actual[n])))
                for a,b in combinations(q,2):
                    v=actual[a]-actual[b]
                    if abs(v)<=1e-9*max(actual[a],actual[b]):ties+=1;continue
                    p=q[a]-q[b];ss=0 if abs(p)<=1e-12*max(q[a],q[b]) else (1 if p>0 else -1)
                    dirs[model].append((1+ss*(1 if v>0 else -1))/2)
        report[str(div)]={'models':len(dirs),'pairRanks':st.mean(st.mean(v)for v in dirs.values()),'medianModelMedianAbsLog2Ratio':st.median(st.median(v)for v in mag.values()),'ties':ties,'modelRanks':{k:st.mean(v)for k,v in dirs.items()}}
        print('global principal prediction',div,report[str(div)],flush=True)
    (B/'global-prediction.json').write_text(json.dumps({'regimeResults':results,'report':report},sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
