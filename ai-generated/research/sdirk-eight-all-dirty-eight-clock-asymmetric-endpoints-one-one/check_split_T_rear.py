#!/usr/bin/env python3
"""Guarded characteristic-zero exclusion of a split pure quartic, all rear laws."""
from split_T_constraints import make
from arithmetic_fast import setup,deg
from check_other_star_rank import primitive,modulo,prim
from flint import nmod_poly
from functools import reduce
from sympy import primerange
from sys import argv

def at_d(data,p,h0,u0):
    out=[0]*(max((j for i,j,k in data),default=-1)+1)
    for (i,j,k),c in data.items():out[j]=(out[j]+c*pow(h0,int(i),p)*pow(u0,int(k),p))%p
    return nmod_poly(out,p)

def check(f,E,D):
    e0=list(map(prim,E));D0=[(k,primitive(r),deg(r)[1]) for k,r in D]
    for p in map(int,primerange(11,501)):
        try:q=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if q.degree()!=f.degree():continue
        for h0,c in q.roots():
            if c!=1:continue
            h0=int(h0);U=[modulo(x,p,h0) for x in e0]
            if not any(w.degree()==deg(A)[1] for w,A in zip(U,E)):continue
            G=reduce(lambda a,b:a.gcd(b),U)
            if G.degree()==0:return ('no u',p,h0)
            if G.degree()!=1:continue
            u0=int(G.roots()[0][0]);g=None
            drows=[(k,at_d(R,p,h0,u0),d) for k,R,d in D0]
            stable=[k for k,r,d in drows if r.degree()==d]
            if not stable:continue
            for k,r,_ in drows:
                g=r if g is None else g.gcd(r)
                if g.degree()==0:return ('no d',p,h0,u0,k,stable)
    return None

if __name__=='__main__':
    E,gu,H,T,Q=make()
    assert H.degree()==18
    ff=H.factor()[1];assert sorted((f.degree(),j) for f,j in ff)==[(6,1),(12,1)]
    for phase in argv[1:] or ('S','A3','A2'):
        D,gr,F=setup(phase,True,False,True)
        for f,j in ff:
            w=check(f,E,D)
            print('split quartic; rear phase',phase,'h-degree',f.degree(),w,flush=True)
            assert w is not None
