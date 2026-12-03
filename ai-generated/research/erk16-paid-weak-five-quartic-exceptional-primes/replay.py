#!/usr/bin/env python3
"""Handle all outside-hull exceptional primes over a splitting field."""
from collections import Counter
from hashlib import sha256
from math import comb, lcm, prod
from itertools import combinations, permutations
from functools import reduce
from pathlib import Path
from runpy import run_path
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, fmpz
import sys

sys.set_int_max_str_digits(0)
D=Path(__file__).resolve().parent.parent
source=D/"erk16-paid-weak-five-quartic-projection"/"filter.py"
P=run_path(str(source))["quotients"]()
T=[-625,3250,-6300,4840,-160,-1440,432]
def determinant(A):
    n=len(A)
    return sum((-1)**sum(r[i]>r[j] for i in range(n) for j in range(i+1,n))*
               prod(A[i][r[i]] for i in range(n)) for r in permutations(range(n)))

def kernel(A,F):
    A=[row[:] for row in A]
    d=len(A[0])
    piv=[]
    for j in range(d):
        i=len(piv)
        z=next((r for r in range(i,len(A)) if A[r][j]!=0),None)
        if z is None:
            continue
        A[i],A[z]=A[z],A[i]
        v=A[i][j].inverse()
        A[i]=[v*t for t in A[i]]
        for r in range(len(A)):
            if r!=i:
                u=A[r][j]
                A[r]=[a-u*b for a,b in zip(A[r],A[i])]
        piv.append(j)
    out=[]
    for c in range(d):
        if c not in piv:
            w=[F(0)]*d
            w[c]=F(1)
            for j,r in enumerate(piv):
                w[r]=-A[j][c]
            out.append(w)
    return out

def inner_primitive(C,q,u):
    X=C.gen()
    Q=C(q)
    G=X*(X-u)*Q
    return C([0]+[G[i]/(i+1) for i in range(G.degree()+1)])

def inner_primitive_reflected(C,q,v):
    X=C.gen()
    Q=C(q).compose(1-X)
    G=X*(X-v)*Q
    L=C([0]+[G[i]/(i+1) for i in range(G.degree()+1)])
    return L.compose(1-X)

def check_q(q,u,v,B,C,F,p):
    H=[[sum(a*c for a,c in zip(B[i+j],q)) for j in range(3)] for i in range(6)]
    L=kernel(H,F)
    assert len(L)==1, "unexpected degenerate Hankel kernel"
    Z=C(L[0])
    assert Z.degree()==2
    Q=C(q)
    assert Q.degree()==4
    I=inner_primitive(C,q,u)
    J=inner_primitive_reflected(C,q,v)
    I_gcd=Z.gcd(I)
    J_gcd=Z.gcd(J)
    assert I_gcd.is_one() and J_gcd.is_one()
    return (str(u),str(v),str(Z.monic()),I_gcd.degree(),J_gcd.degree())

for p in (151969,90388477266463,622290605501492615306086577):
    assert fmpz(p).is_prime()
    Pc=fmpz_mod_poly_ctx(p)
    extra=reduce(lambda a,b:a.gcd(b),[Pc(q) for q in P])
    assert extra.degree()==1
    H=Pc(T)*Pc([-5,8])*extra
    _,factors=H.factor()
    degrees=[f.degree() for f,_ in factors]
    degree=lcm(*degrees)
    F=fq_default_ctx(p,degree,'w')
    C=fq_default_poly_ctx(F)
    A=C([int(c) for c in H.coeffs()])
    roots=A.roots()
    assert sum(m for _,m in roots)==A.degree()
    roots=[a for a,_ in roots if a!=0 and a!=1]
    assert len(roots)==8
    inv=lambda d:F(pow(d,-1,p))
    rank_record=Counter()
    inner_record=[]
    for u in roots:
        for v in roots:
            z=1-v
            M=[[u**i*inv(i+j+2) for i in range(5)] for j in (0,1)]
            M += [[sum((-v)**k*comb(i,k)*inv(k+j+2) for k in range(i+1))
                   for i in range(5)] for j in (0,1)]
            Q=kernel(M,F)
            rank_record[len(Q)]+=1
            beta=lambda j:inv((j+2)*(j+3))
            B=[[beta(i+j+2)-(u+z)*beta(i+j+1)+u*z*beta(i+j)
                for i in range(5)] for j in range(8)]
            def Hr(q):
                return [sum(c*a for c,a in zip(q,b)) for b in B]
            def minors(v):
                return [determinant([[v[i+j] for j in range(3)] for i in rr])
                        for rr in combinations(range(6),3)]
            if len(Q)==1:
                if any(c!=0 for c in minors(Hr(Q[0]))):continue
                record=check_q(Q[0],u,v,B,C,F,p)
                inner_record.append(record)
            elif len(Q)==2:
                a,b=map(Hr,Q)
                at_inf=any(c!=0 for c in minors(b))
                polys=minors([C([x,y]) for x,y in zip(a,b)])
                gg=reduce(lambda a,b:a.gcd(b),polys)
                assert gg.is_one() and at_inf, (p,"needs full projective solver",str(u),str(v),str(gg),at_inf)
            else: raise RuntimeError("higher kernel dimension")
    assert rank_record=={1:57,2:7} and len(inner_record)==1
    print("prime",p,"quotient gcd",str(extra),"splitting-degree",degree,"roots",len(roots),
          "dimensions",sorted(rank_record.items()),"inner checks",inner_record,flush=True)
print("OK: the actual inner primitive gates exclude all three remaining characteristic fibres")
