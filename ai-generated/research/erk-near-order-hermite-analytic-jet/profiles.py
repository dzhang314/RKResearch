#!/usr/bin/env python3
"""Exact principal B-series comparison of confluent Hermite and order-p Taylor."""
from run_analytic import *
from core import trees,fac,sym,height
from functools import lru_cache
from math import sqrt
def profiles(p):
    A,b,ix,_c=limit_table(p);one=[Q(0)]*p
    for bi,off,k in ix:
        if not k:one[off]=1
    unit=tuple(one)
    def mult(a,b):
        return tuple(sum((a[off+j]*b[off+k-j]for j in range(k+1)),Q(0))for bi,off,k in ix)
    @lru_cache(None)
    def av(t):
        v=phi(t)
        return tuple(sum((a*v[j]for j,a in row),Q(0))for row in A)
    @lru_cache(None)
    def phi(t):
        v=unit
        for ch in t:v=mult(v,av(ch))
        return v
    def residual(t):return fac(t)*sum(a*phi(t)[j]for j,a in b)-1
    for n in range(1,p+1):
        assert all(residual(t)==0 for t in trees(n))
    rs=[];es=[];te=[];by={}
    for t in trees(p+1):
        r=residual(t);v=Q(r,fac(t)*sym(t));tv=Q(-1,fac(t)*sym(t))
        rs.append(r);es.append(v);te.append(tv)
        h=height(t);q=by.setdefault(h,[0,0,0]);q[0]+=1;q[1]+=r==0;q[2]+=abs(r)<=1
        if h==p+1:assert r==-1
    def ratios(a,b):
        return dict(L1=float(sum(map(abs,a))/sum(map(abs,b))),
                    L2=float(G.sqrt(sum(v*v for v in a)/sum(v*v for v in b))),
                    Linf=float(max(map(abs,a))/max(map(abs,b))))
    out=dict(p=p,n=len(rs),exactPrincipal=sum(r==0 for r in rs),
             noLargerRelative=sum(abs(r)<=1 for r in rs),relative=ratios(rs,[Q(-1)]*len(rs)),
             conventional=ratios(es,te),heightCounts={str(h):v for h,v in sorted(by.items())},
             maxRelativeResidual=str(max(map(abs,rs))),maxConventionalResidual=str(max(map(abs,es))))
    return out
def main():
    ans=[profiles(p)for p in (7,8,9,12)]
    (HERE/'principal-profiles.json').write_text(json.dumps(ans,sort_keys=True,indent=1)+'\n')
    for x in ans:print(x['p'],x['n'],x['exactPrincipal'],x['noLargerRelative'],x['relative'],x['conventional'])
if __name__=='__main__':main()
