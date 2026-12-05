#!/usr/bin/env python3
"""Principal truncation profiles. Exact rational residuals; statistics are exploratory.
Usage: python profile.py /path/to/RKResearch/ai-generated/research
Requires numpy, scipy, gmpy2, mpmath for published benchmark imports."""
import argparse, gzip, json, math, sys
from collections import defaultdict, Counter
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from statistics import median
from scipy.stats import spearmanr
def load(root):
    for name in ('erk-roundoff-mpfr-precision-sweep','erk-accuracy-measures-first-comparison','erk-accuracy-measures-domain-holdout'):
        sys.path.insert(0,str(root/name))
    import broad_study as test
    return test
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*math.prod(map(fac,t))
@lru_cache(None)
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(k) for k in Counter(t).values())
@lru_cache(None)
def arity(t):return max((len(t),*map(arity,t)))
@lru_cache(None)
def profile(t):
    c=Counter([len(t)])
    for x in t:c.update(dict(profile(x)))
    return tuple(sorted(c.items()))
def coeffs(tab,ts):
    A,b=tab;s=len(b)
    a=[[(j,F(v)) for j,v in enumerate(row) if v] for row in A];bb=[(i,F(v)) for i,v in enumerate(b) if v]
    @lru_cache(None)
    def phi(t):
        if not t:return (F(1),)*s
        vs=[ap(x) for x in t]
        return tuple(math.prod(y[i] for y in vs) for i in range(s))
    @lru_cache(None)
    def ap(t):
        v=phi(t)
        return tuple(sum((x*v[j] for j,x in row),F(0)) for row in a)
    return {t:sum((w*phi(t)[i] for i,w in bb),F(0))-F(1,fac(t)) for t in ts}
def scores(tab,n,ts):
    R=coeffs(tab,ts);E={t:r/sym(t) for t,r in R.items()};rel={t:r*fac(t) for t,r in R.items()}
    g=sum((r*r/sym(t) for t,r in R.items()),F(0))
    out={'gaussianG2':g, 'principalL1':sum(map(abs,E.values()))}
    for d in range(1,n):
        good=[t for t in ts if arity(t)<=d]
        out[f'D{d}']=max(abs(rel[t]) for t in good)
        by=defaultdict(F);exact=defaultdict(F)
        for t in good:
            k=profile(t);by[k]+=E[t];exact[k]+=F(1,fac(t)*sym(t))
        out[f'J{d}']=max(abs(v/exact[k]) for k,v in by.items())
        # Monomial y'=y^d from y(0)=1: all signs and relative normalization fixed.
        numer=F(0);den=F(0)
        for t in good:
            df=math.prod(math.prod(d-k for k in range(j))**b for j,b in profile(t))
            numer+=df*E[t];den+=df*F(1,fac(t)*sym(t))
        out[f'M{d}']=abs(numer/den)
    out.update(linear=out['D1'], branched=max((abs(rel[t]) for t in ts if arity(t)>=2),default=F(0)),
               relativeMax=out[f'D{n-1}'],quadraticMonomial=out['M2'])
    # Uniformly labelled rooted tree order-n RMS squared times n^(n−1)/n!
    assert sum(F(1,sym(t)) for t in ts)*math.factorial(n)==n**(n-1)
    return out
def evaluate(root,test,S):
    a=json.loads(gzip.decompress((root/'erk-accuracy-measures-domain-holdout'/'aggregates.json.gz').read_bytes()))
    domains={};d={}
    for m,sys,dm,div,bits,k,metrics in a['groups']:
        if bits!=53:continue # truncation data are identical between both low precisions
        domains[sys]=dm
        for i in (0,2):d[m,sys,div,i]=metrics[i][1]
    affine=set(test.S.LINEAR)|{'reversible reaction'}
    non_affine={n for n in domains if n not in affine}
    degrees={'quadratic drag':2,'bimolecular reaction':2,'replicator competition':2,'gravitational vertical drag':2,'radial damped rotor':3,'radiative cooling':4}
    def feature(m,k,sys,p):
        s=S[m];n=p+1
        degree=1 if sys in affine else min(degrees.get(sys,n-1),n-1)
        if k=='affineSplit':k='linear' if degree==1 else 'relativeMax'
        if k=='degreeSplit':k='D'+str(degree)
        if k=='scalarMonomial':k='M'+str(degree)
        return s[k] # for pretty or exact dims, G² gives the identical ranks as G
    feature_names=['principalL1','relativeMax','gaussianG2','linear','branched','quadraticMonomial','affineSplit','degreeSplit','scalarMonomial']
    results={}
    for p in (2,3,4,5):
        mm=[m for m,(q,_) in test.suite.items() if q==p]
        for j in (0,2):
            for k in feature_names:
                detailed={}
                for sys in sorted(domains):
                    v=[feature(m,k,sys,p) for m in mm]
                    rv=[{b:i for i,b in enumerate(sorted(set(v)))}[x] for x in v]
                    if len(set(rv))<2:continue
                    rs=[]
                    for div in (1,2):
                        ys=[d[m,sys,div,j] for m in mm]
                        if len(set(ys))>1:rs.append(float(spearmanr(rv,ys).statistic))
                    if rs:detailed[sys]=median(rs)
                def bysys(ss):
                    dom=defaultdict(list)
                    for n in ss:
                        if n in detailed:dom[domains[n]].append(detailed[n])
                    return round(median(median(v) for v in dom.values()),6) if dom else None
                key=p,j,k
                results['|'.join(map(str,key))]={'all':bysys(domains),'linear':bysys(affine),'nonlinear':bysys(non_affine),'by_system':detailed}
    return results
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('research',type=Path)
    p.add_argument('--out',type=Path,default=Path('.'));args=p.parse_args();root=args.research.resolve();test=load(root)
    S={m:scores(t,p+1,test.trees(p+1)) for m,(p,t) in test.suite.items() if p in (2,3,4,5)}
    (args.out/'profiles.json').write_text(json.dumps({m:{k:str(v) for k,v in q.items()} for m,q in S.items()},sort_keys=True,indent=1)+'\n')
    r=evaluate(root,test,S)
    (args.out/'validation.json').write_text(json.dumps(r,sort_keys=True,indent=1)+'\n')
    for p in (2,3,4,5):
        print('p=',p,'final, medians of domain medians: all, affine, nonlinear')
        for k in ('principalL1','relativeMax','gaussianG2','linear','branched','quadraticMonomial','affineSplit','degreeSplit','scalarMonomial'):
            rec=r[f'{p}|2|{k}'];print(k,*[rec[x] for x in ('all','linear','nonlinear')])
if __name__=='__main__':main()
