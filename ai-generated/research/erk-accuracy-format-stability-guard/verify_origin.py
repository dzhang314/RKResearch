#!/usr/bin/env python3
"""Small exact rational regressions for the storage-dependent origin geometry."""
from pathlib import Path
from fractions import Fraction as Q
import argparse,collections,gzip,json
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def poly(T):
    A,b=T;A=[list(map(Q,r))for r in A];b=list(map(Q,b))
    v=[Q(1)]*len(b);z=[Q(1)]
    for i in range(len(b)):
        z.append(dot(b,v));v=[dot(r,v)for r in A]
    return z
def imag(c):
    x=[Q(0)]*len(c)
    for i,a in enumerate(c):
        for j,b in enumerate(c):
            if i%2==j%2:x[(i+j)//2]+=(-1)**(i//2+j//2)*a*b
    x[0]-=1
    assert x[0]==0 and x[1]==c[1]**2-2*c[2]
    return x
def nearest_third(q):
    # 1/3 lies in binade [1/4,1/2); no tie.
    n,r=divmod(2**(q+1),3)
    return Q(n+int(r==2),2**(q+1))
def formulas(q):
    u=Q(1,2**q);x=nearest_third(q);k=3*x;alpha=k-1
    assert x-Q(1,3)==(-1)**q*u/6 and alpha==(-1)**q*u/2
    P=[Q(1),k,k/2,k/6,k/24];T=[Q(1),Q(1),Q(1,2),(x+1)/8,x/8]
    assert imag(P)==[0,k*alpha,-k*alpha/12,-k*k/72,k*k/576]
    assert imag(T)==[0,0,0,(x*x-6*x+1)/64,x*x/64]
    assert x*x-6*x+1<0
    return P,T
def main():
    a=argparse.ArgumentParser();a.add_argument('--repo',type=Path,required=True);args=a.parse_args()
    Z=json.load(gzip.open(args.repo/'erk-accuracy-memory-electrodiffusion-holdout'/'format-tables.json.gz','rt'))
    for q in range(2,201):formulas(q)
    n0={11:(31,19),24:(21,29),53:(22,28),113:(27,23)}
    for q in n0:
        r,c=formulas(q);count=collections.Counter()
        for m in Z:
            if m['id']=='HeHuangQD4':continue
            v=poly(m['rounded'][str(q)]);assert v[1]>0
            if m['id']=='Classical RK4':assert v==r
            if m['id']=='Three-eighths RK4':assert v==c
            p=imag(v);k=next(i for i,x in enumerate(p)if x);s=1 if p[k]>0 else -1
            count[2*k,s]+=1
        assert count=={(2,-1):n0[q][0],(2,1):n0[q][1],(6,-1):1}
    print('EXACT ORIGIN GEOMETRY REGRESSIONS PASS')
if __name__=='__main__':main()
