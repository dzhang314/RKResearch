#!/usr/bin/env python3
"""Exact full-step stochastic distributions and finite multi-step variance bound."""
from pathlib import Path
import sys
from collections import defaultdict
from stochastic import Q,near,load,rne,tape,pow2
def one_step(nodes,out,y,q):
    d=defaultdict(lambda:Q(0));m=len(nodes)
    def rec(i,ns,prob):
        if i==m:
            x=out[0]*y+sum(a*b for a,b in zip(out[1:],ns));d[x]+=prob;return
        x=nodes[i][0]*y+sum(a*b for a,b in zip(nodes[i][1:],ns));lo,hi,p=near(x,q)
        if not p:rec(i+1,ns+[Q(0)],prob);return
        rec(i+1,ns+[lo-x],prob*(1-p));rec(i+1,ns+[hi-x],prob*p)
    rec(0,[],Q(1));assert sum(d.values())==1
    return d
def main(base,baseline):
    T=load(base,baseline)
    for n in ('Heun','Midpoint','RK2 a=0.1'):
        for q in (4,6):
            for z in (Q(-1,2),Q(-1),Q(-2)):
                nodes,out,bound,_=tape(rne(T[n][2],q),z,q,final_add=True)
                R=out[0];y0=Q(5,4);d={y0:Q(1)}
                for k in range(1,4):
                    new=defaultdict(lambda:Q(0))
                    for y,p in d.items():
                        for x,v in one_step(nodes,out,y,q).items():new[x]+=p*v
                    d=new;assert sum(d.values())==1
                    mean=sum(y*p for y,p in d.items());var=sum((y-mean)**2*p for y,p in d.items())
                    assert mean==y0*R**k
                    assert var<=((R*R+bound)**k-R**(2*k))*y0*y0
                print(n,q,str(z),'3-step states',len(d),'variance',str(var),flush=True)
    print('Exact global stochastic expectation and variance bounds passed for 54 step distributions.')
if __name__=='__main__':main(*(Path(s).resolve()for s in sys.argv[1:3]))
