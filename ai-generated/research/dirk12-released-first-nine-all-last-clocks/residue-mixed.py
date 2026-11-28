#!/usr/bin/env python3
"""All actual body/support possibilities for a released-mini mixed reduction."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path
from runpy import run_path
import sys,json
R=run_path(str(Path(__file__).with_name('released-fiber.py')))
RS=run_path(str(Path(__file__).with_name('finite-shapes.py')))
def red(a,p):
    a=Q(a);return a.numerator*pow(a.denominator,-1,p)%p
def poly(xs,p):
    f=[1]
    for x in xs:f=[(a-x*b)%p for a,b in zip([0]+f,f+[0],strict=True)]
    return f
@lru_cache(None)
def F(p):
    r=R['F']['ym']
    # Body coefficients produce degree at most 11 physical integrals.
    U={(k,j):red(r(k,j),p) for k in range(12) for j in range(6) if k+j<=11}
    ell=[red(R['ellX'](k),p) for k in range(7)]
    return U,ell
def gates(z,u,c,d,p):
    G=poly((z,u,c,d),p);mu,ell=F(p)
    def I(k,j):return sum(a*mu[k+i,j] for i,a in enumerate(G))%p
    n0,n1,n2,n3=[I(i,3) for i in range(1,5)]
    H=(n0*n2-n1*n1)%p
    N=(n0*n3-n1*n2)%p
    T=(n1*n3-n2*n2)%p
    J={j:(H*I(3,j)-N*I(2,j)+T*I(1,j))%p for j in (1,2)}
    def m(k):return sum(a*ell[i+k]*pow(z,i+k,p) for i,a in enumerate(G))%p
    L0,L1=m(1),m(2)
    W={j:(L1*I(1,j)-L0*I(2,j))%p for j in (2,3,5)}
    f={j:(I(1,j),I(2,j),I(3,j)) for j in (1,2)}
    m0,m1,m2=f[1];v0,v1,v2=f[2]
    theta=m2*(n1*v0-n0*v1)-v2*(n1*m0-n0*m1)+n2*(m0*v1-m1*v0)
    E=(10*J[1]*W[3]-30*J[2]*W[2]+6*theta*W[5])%p
    return H,J[2],L0,L1,E
def census(p,ratio=2):
    counts,shapes=RS['shapes'](p)
    D={C:[] for C,H in shapes}
    for C,H in shapes:D[C].append(H)
    out={};S=Counter()
    m=min(map(len,D))
    for C,HH in sorted(D.items()):
      for z in C:
        u=z*ratio%p
        if u not in C or u==z:continue
        if len(C)!=6:continue
        for c,d in combinations([r for r in C if r not in (z,u)],2):
            A=gates(z,u,c,d,p)
            S['all']+=1
            if not A[4]:
                S['top']+=1
                S['H/J2 units' if A[0] and A[1] else 'unpaid scalar guard']+=1
                S['nonzero cut' if A[2] or A[3] else 'zero cut']+=1
                out[(C,z,u,c,d)]=(HH,A)
    return m,dict(S),out

if __name__=='__main__':
    for pp in (map(int,sys.argv[1:]) if len(sys.argv)>1 else (13,17,19,23,29)):
        n,C,U=census(pp)
        print(pp,'min reduced offset support',n,'counts',C,flush=True)
        print('compatible z residues',sorted({x[1] for x in U}),flush=True)
        Path(f'released-mixed-residues-{pp}.json').write_text(json.dumps([list(q)+list(v) for q,v in sorted(U.items())],separators=(',',':'))+'\n')
