#!/usr/bin/env python3
"""Exact twelve-site dual-cut reciprocal condition for the compressed two-copy bank."""
from fractions import Fraction as Q
from itertools import combinations,permutations
from math import prod,lcm,gcd
from functools import cache
from pathlib import Path
import argparse,json
from early5 import poly,prim,cards,dot,paid,strip as unpaid0

def unpaid(x):return unpaid0(abs(x)) if x else 0
def Y(p):return [u-v for u,v in zip(p+[0],[0]+p,strict=True)]
def ypow(p,j):
    for _ in range(j):p=Y(p)
    return p
@cache
def ymom(P,j):return prim(ypow(list(P),j),Q(1))
def val(f,t):
    r=Q(0)
    for a in f[::-1]:r=r*t+a
    return r
C=tuple(map(Q,('1/18','1/6','1/4','1/3','1/2','2/3','5/6')))
def offset(C):
    assert not ymom((Q(0),*poly(C)),3)
    return {x:-ymom((Q(0),*P),3)/(6*x) for x,P in zip(C,cards(C),strict=True)}

def ratio(C,z,u,pair):
    G=tuple(x for x in C if x not in (z,u,*pair))
    assert len(G)==3
    f=tuple(poly((Q(0),z,u,*G)))
    r,s=pair
    A={(x,j):ymom((Q(0),*poly(t for t in C if t!=x)),j) for x in pair for j in (1,2,3)}
    if not A[r,3] or not A[s,3]:return None,None
    B={j:-6*(A[s,j]/A[s,3]-A[r,j]/A[r,3])/(s-r) for j in (1,2)}
    a,b=30*ymom(f,2)+B[1]*ymom(f,5),10*ymom(f,3)+B[2]*ymom(f,5)
    return a,b

def weight(C,heads):
    T=(Q(0),Q(1),*C,*heads)
    if len(set(T))!=12:return None
    A=tuple(prim(P,Q(1)) for P in cards(T))
    return dict(zip(T,A,strict=True))

if __name__=='__main__':
    for z,u in ((Q(5,6),Q(1,2)),(Q(5,6),Q(1,4))):
        D=offset(C);r=[x for x in C if x not in (z,u)]
        print('copies',z,u,'offsets:',D,flush=True)
        for A in combinations(r,2):
            a,b=ratio(C,z,u,A)
            print('early pair',A,'sum',a/b if b else ('any' if not a else 'none'),'unpaid denom',unpaid((a/b).denominator) if b else 0,flush=True)
