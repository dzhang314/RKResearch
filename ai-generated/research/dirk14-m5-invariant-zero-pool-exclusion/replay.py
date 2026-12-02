#!/usr/bin/env python3
"""Fixed-grid fifth contacts for the true zero-pooled invariant overlap."""
from itertools import combinations
from math import isqrt

D = [1,-27,225,-825,1485,-1287,429]
ROOTS = {202751: [8122,39185,86172,116580,163567,194630],
         202987: [9318,19286,22445,180543,183702,193670]}
EXPECTED = {202751: (151411,166167,73438,186293),
            202987: (15831,167497,78163,70379)}


def mul(f,g,p):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]=(h[i+j]+a*b)%p
    return h


def hull(roots,p):
    f=[1]
    for r in roots:
        f=mul(f,[-r,1],p)
    return f


def integral_at(f,t,p):
    return sum(a*pow(t,i+1,p)*pow(i+1,-1,p)
               for i,a in enumerate(f))%p


def det3(M,p):
    (a,b,c),(d,e,f),(g,h,i)=M
    return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%p


def check(p,rs):
    assert p>7 and all(p%i for i in range(2,isqrt(p)+1))
    assert D[-1]%p and len(rs)==len(set(rs))==6
    assert [x%p for x in D]==[(D[-1]*x)%p for x in hull(rs,p)]
    assert 0 not in rs and 1 not in rs
    s=[1,1,1,1]; nt=0; nq=0
    for triple in combinations(rs,3):
        v=hull(triple,p)
        x_v=[0]+v
        x2_v=[0,0]+v
        mat=[]
        for r in triple:
            j1,j2=integral_at(x_v,r,p),integral_at(x2_v,r,p)
            mat.append([j1,r*j1,j2])
        d=det3(mat,p)
        assert d
        nt+=1
        s[0]=s[0]*d%p
        for t in (r for r in rs if r not in triple):
            xv4=mul(x_v,[-t,1],p)
            vals=[integral_at(x_v,t,p), integral_at(xv4,t,p), integral_at([0]+xv4,t,p)]
            assert all(vals)
            nq+=1
            for j,value in enumerate(vals,1): s[j]=s[j]*value%p
    assert (nt,nq)==(20,60)
    assert tuple(s)==EXPECTED[p]
    print(f"{p}: 20 collinearity and 60+60+60 primitive contacts, products {tuple(s)}")


if __name__=="__main__":
    for p,rs in ROOTS.items():
        check(p,rs)
