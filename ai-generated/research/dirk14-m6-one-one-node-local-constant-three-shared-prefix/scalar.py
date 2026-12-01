#!/usr/bin/env python3
"""Exact fixed annihilator and affine-tail cards for the three-shared branch."""
from itertools import combinations, permutations
from math import isqrt
D=[1,-27,225,-825,1485,-1287,429]
for p in (1237,202751,202987):
    assert p>7 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    def at(A,x):
        y=0
        for a in reversed(A):y=(y*x+a)%p
        return y
    def mul(A,x):
        B=[0]*(len(A)+1)
        for i,a in enumerate(A):
            B[i]=(B[i]-x*a)%p
            B[i+1]=(B[i+1]+a)%p
        return B
    def det(A):
        n=len(A)
        z=0
        for perm in permutations(range(n)):
            d=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
            for i in range(n):d=d*A[i][perm[i]]%p
            z=(z+d)%p
        return z
    grid=[x for x in range(p) if at(D,x)==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    full=[429]
    for x in grid:full=mul(full,x)
    assert full==[c%p for c in D]
    counts=[1]*5; nt=0; nf=0
    for seen in combinations(grid,3):
        W=[1]
        for x in seen:W=mul(W,x)
        A=[0,0]+[v*pow(i+2,-1,p)%p for i,v in enumerate(W)]
        B=[0,0,0]+[v*pow(i+3,-1,p)%p for i,v in enumerate(W)]
        d=det([[at(A,x),x*at(A,x),at(B,x)] for x in seen])
        assert d!=0
        counts[0]=counts[0]*d%p
        nt+=1
        for a in grid:
            if a in seen:continue
            sites=seen+(a,)
            ratios=[]
            for x in sites:
                u=at(A,x)
                assert u!=0
                counts[1]=counts[1]*u%p
                ratios.append(at(B,x)*pow(u,-1,p)%p)
            qs=[]
            delta=1
            for i,x in enumerate(sites):
                for y in sites[:i]:delta=delta*(x-y)%p
            assert delta
            for j in (0,1):
                s=0
                for i,x in enumerate(sites):
                    q=1
                    for k,y in enumerate(sites):
                        if k!=i:q=q*(x-y)%p
                    s=(s+pow(x,j,p)*ratios[i]*pow(q,-1,p))%p
                independent=det([[1,x,x*x,pow(x,j,p)*ratios[i]] for i,x in enumerate(sites)])
                assert independent==delta*s%p
                qs.append(s)
            q0,q1=qs
            assert q0
            counts[2]=counts[2]*q0%p
            for x in grid:
                v=(q1-x*q0)%p
                assert v
                counts[3]=counts[3]*v%p
            counts[4]=counts[4]*at(A,a)%p
            nf+=1
    assert (nt,nf)==(20,60)
    print(p,"20 determinant and 60 affine projective fibres",counts)
