#!/usr/bin/env python3
"""Exact leading quadratic-pair defects, direct arithmetic and quantization scores."""
import json,gzip,math,statistics as st
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
import gmpy2 as G
from optima import weights,tree_info
from summarize import NAMES,sign
H=Path(__file__).resolve().parent
T=json.loads((H/'tables.json').read_text())['methods']
d=json.load(gzip.open(H/'local-results.json.gz','rt'))
tree,fac,sym=tree_info()
def norm(x):return math.sqrt(float(sum(a*a for a in x)))
def scores():
    out={}
    for name,m in T.items():
        A,b=(tuple(tuple(F(a)for a in r)for r in m['tableau'][0]),tuple(F(v)for v in m['tableau'][1]))
        wt=weights((A,b))
        @lru_cache(None)
        def prod(u,v):return tuple((*u,v)) # ordering irrelevant to Butcher weight
        ep=[]
        for k in range(2,6):
            z=[]
            for i in range(1,k):
                for u in tree(i):
                    for v in tree(k-i):
                        e=(wt(u)*wt(v)-wt(prod(u,v))-wt(prod(v,u)))/(2*sym(u)*sym(v));z.append(e)
            if k<=4:assert not any(z)
            else:ep=z
        # Ideal operation-level output/small-step energies inherited from previous packet.
        def power2(x):
            x=abs(x);a=x.numerator;b=x.denominator
            return bool(a and a&(a-1)==0 and b&(b-1)==0)
        pref=[];z=F(0)
        for w in b:
            if w:z+=w;pref.append(z)
        cb2=sum(w*w for w in b if w and not power2(w))+sum(w*w for w in pref[1:])
        cs2=sum(w*w for w,row in zip(b,A)if any(row));bb=sum(w*w for w in b)
        s={'quadratic-pair-L2':float(sum(x*x for x in ep)),'quadratic-pair-Linf':float(max(map(abs,ep))),
           'relative-L1':float(sum(map(abs,map(F,m['residuals'])))),
           'relative-L2':float(sum(x*x for x in map(F,m['residuals']))),
           'conventional-L1':float(sum(map(abs,map(F,m['errors'])))),
           'conventional-L2':float(sum(x*x for x in map(F,m['errors']))),
           'C_b_squared':float(cb2),'C_s_squared':float(cs2),'small-step':float(cb2+cs2),'small-step-oracle':float(cb2+cs2+bb),'bNorm2':float(bb)}
        for q in (11,24,53):
            with G.context(precision=q):
                aq=[tuple(G.mpq(G.mpfr(G.mpq(a.numerator,a.denominator))) for a in row)for row in A];bq=[G.mpq(G.mpfr(G.mpq(a.numerator,a.denominator)))for a in b]
            c=[sum(row)for row in aq]
            s[f'order1-{q}']=float(abs(sum(bq)-1)*2**q)
            s[f'order2-{q}']=float(abs(sum(x*y for x,y in zip(bq,c))-G.mpq(1,2))*2**q)
        out[name]=s
    return out
def pairrank(scores,metric,target,keep=None,div=None):
    rows={};rat=[]
    for n,z in d.items():
        if keep is not None and n not in keep:continue
        by=defaultdict(dict)
        for r in z['rows']:
            if div and r['div']!=div:continue
            v=target(r)
            if v is not None:by[(r['state'],r['div'])][r['method']]=v
        a=[]
        for pp in by.values():
            for i,j in combinations(pp,2):
                x,y=pp[i],pp[j];s=sign(x,y,1e-9*max(x,y))
                if not s:continue
                spi=scores[i][metric];spj=scores[j][metric]
                t=sign(spi,spj,1e-12*max(spi,spj));a.append((1+s*t)/2)
        if a:rows[n]=st.mean(a)
    return st.mean(rows.values())if rows else None
def main():
    p=scores();print('score table',json.dumps(p,sort_keys=True),flush=True)
    keep={n for n,z in d.items()if n!='rayleigh-gradient-sphere' and any(r['invariants']for r in z['rows'])}
    q=lambda r:math.sqrt(st.mean(x*x for x in r['invariants'])) if r['invariants'] else None
    print('Quadratic invariant rank,7 models', {k:pairrank(p,k,q,keep,2) for k in ('quadratic-pair-L2','quadratic-pair-Linf','relative-L1','relative-L2','conventional-L1','conventional-L2')})
    for q0 in (11,24,53):
        print('Arithmetic rank',q0,{k:pairrank(p,k,lambda r:r['rounded'][str(q0)][2])for k in ('C_b_squared','small-step','small-step-oracle','bNorm2')})
        print('Coefficient rank',q0,{k:pairrank(p,k,lambda r:r['rounded'][str(q0)][0])for k in (f'order1-{q0}',f'order2-{q0}')})
    (H/'geometric-scores.json').write_text(json.dumps(p,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main()
