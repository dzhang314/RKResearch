#!/usr/bin/env python3
"""Exact Cauchy degree/support ledger, with two independent residue routines."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from sys import argv

assert argv[1:] in ([],['direct'])
direct=argv[1:]==['direct']
GQ=tuple(range(7))
def poly(roots):
    n=len(roots)
    return tuple((-1)**(n-i)*sum(prod(s) for s in combinations(roots,n-i)) for i in range(n+1))
def at(p,x):
    return sum(c*x**i for i,c in enumerate(p))
def eval_hull(roots,t):
    return at(poly(roots),t) if direct else prod(t-x for x in roots)
def deriv(roots,t):
    if direct:
        p=poly(roots)
        return at(tuple(i*c for i,c in enumerate(p) if i),t)
    return prod(t-x for x in roots if t!=x)
for e in range(4):
    for h in range(e,4):
        J=GQ[:e]
        K=J+tuple(range(11,19-e))
        F=GQ[e:]
        B=F[:h-e]
        T=F[h-e:]
        U=B+(27,)*(3-h)
        u=(27,)*(3-h)
        assert len(K)==8 and len(F+K)==15-e and set(F).isdisjoint(K)
        assert len(U)==3-e and len(T)==7-h and len(J+B)==h
        if e:
            assert len(U)+e-1==2 and len(F)+e-1==6
        d={t:-Q(eval_hull(U,t),deriv(F+K,t)) for t in F+K}
        dw={t:Q(1,deriv(K,t)) for t in K}
        assert sum(bool(v) for v in d.values())==15-h
        assert all(sum(t**j*w for t,w in d.items())==0 for j in range(11))
        assert all(sum(t**j*w for t,w in dw.items())==0 for j in range(7))
        for t in F+K:
            assert eval_hull(F,t)*d[t]+eval_hull(U,t)*dw.get(t,0)==0
            assert eval_hull(T,t)*d[t]+eval_hull(u,t)*dw.get(t,0)==0
        for t in K:
            assert d[t] and eval_hull(u,t)
            assert dw[t]/d[t]==-Q(eval_hull(T,t),eval_hull(u,t))
        assert all(d[t]==dw.get(t,0)==0 for t in B)
        if h==3:
            dw2={t:-eval_hull(T,t)*w for t,w in dw.items()}
            assert all(sum(t**j*v for t,v in dw2.items())==0 for j in range(3))
        print("actual/shared gcd degrees; live q pools; second-moment rank",e,h,15-h,e)
