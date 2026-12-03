#!/usr/bin/env python3
"""Reconstruct the pinned weak-five filter and verify selected paid fibres."""
from collections import Counter
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_poly, nmod_poly
from functools import reduce
from itertools import combinations, permutations
from hashlib import sha256
from math import comb,lcm,prod
from pathlib import Path
import sys

D=Path(__file__).resolve().parent.parent
original=D/"erk16-weak-five-quartic-split-projective"/"replay_filter.py"
source=original.read_text()
assert sha256(original.read_bytes()).hexdigest()=="356682982c3c06dab45145285571d4969aa3623d4cdb9865645e9e68522275a4"
scope={}
pre=source.split('mats, paid103 = build()')[0].replace(
    'int(ET.dup_resultant(A[m:], B[n:], ZZ))',
    'int(fmpz_poly(A[m:][::-1]).resultant(fmpz_poly(B[n:][::-1])))')
assert pre.count("    normalized = []")==1
assert pre.count("        assert content > 0")==1
pre=pre.replace("    normalized = []","    normalized = []; arithmetic_scales=[]")
pre=pre.replace("        assert content > 0",
                "        assert content > 0\n        arithmetic_scales.append((scale,content))")
pre=pre.replace("    return mats,paid103","    return mats,paid103,arithmetic_scales")
scope["fmpz_poly"]=fmpz_poly
exec(pre,scope)
mats,paid103,scales=scope["build"]()
assert paid103 and len(scales)==20
def paid_part(x):
    for p in (2,3,5,7,11,13):
        while x%p==0:
            x//=p
    return x
assert all(paid_part(a)==paid_part(b)==1 for a,b in scales)
print("all 20 clearing and content scales factor into 16!-paid primes",flush=True)
BOUND=scope["BOUND"]
sample=scope["sample"]
samples=list(zip(*(sample(mats,i) for i in range(BOUND+1))))
F=tuple(scope["interpolate"](list(v)) for v in samples)
cut=scope["B"]
assert [f.degree() for f in F]==[630,630]
assert [f.eval(-1) for f in F]==list(sample(mats,-1))
assert [f.eval(BOUND+1) for f in F]==list(sample(mats,BOUND+1))
data=[]
for f in F:
    h,r=scope["s"].div(f,cut)
    assert r.is_zero and h.degree()==531
    data.append(list(map(int,h.all_coeffs()[::-1])))
assert [scope["digest"](scope["s"].Poly.from_list(a[::-1],scope["U"],domain=scope["ZZ"])) for a in data]==[
    '7b9a3589e60b5af7af90f7a4f8e1069ffb1acd42105209786718e20874bb28e4',
    '098b801a8631373bbc7ca06fb3c70649521e34aca9ffce22863d09eabac83be7']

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

primes=list(map(int,scope["s"].primerange(17,1000)))
assert len(primes)==162 and primes[0]==17 and primes[-1]==997
for p in primes:
    assert scope["s"].isprime(p) and p>16
    extra=nmod_poly(data[0],p).gcd(nmod_poly(data[1],p))
    assert not extra.is_zero()
    H=nmod_poly(T,p)*nmod_poly([-5,8],p)*extra
    _,factors=H.factor()
    degrees=[f.degree() for f,_ in factors]
    deg=lcm(*degrees)
    assert deg<=24
    F=fq_default_ctx(p,deg,'w')
    C=fq_default_poly_ctx(F)
    A=C([int(c) for c in H.coeffs()])
    roots=A.roots()
    assert sum(m for _,m in roots)==A.degree()
    roots=[b for b,_ in roots if b!=0 and b!=1]
    inv=lambda d:F(pow(d,-1,p))
    record=Counter()
    residual=[]
    for u in roots:
        for v in roots:
            z=1-v
            M=[[u**i*inv(i+j+2) for i in range(5)] for j in (0,1)]
            M += [[sum((-v)**k*comb(i,k)*inv(k+j+2) for k in range(i+1))
                   for i in range(5)] for j in (0,1)]
            B=kernel(M,F)
            record[len(B)]+=1
            beta=lambda j:inv((j+2)*(j+3))
            def H(q):
                return [sum(c*(beta(i+j+2)-(u+z)*beta(i+j+1)+u*z*beta(i+j))
                            for i,c in enumerate(q)) for j in range(8)]
            def minors(v):
                return [determinant([[v[i+j] for j in range(3)] for i in rr])
                        for rr in combinations(range(6),3)]
            if len(B)==1 and any(c!=0 for c in minors(H(B[0]))):
                continue
            if len(B)==2:
                a,b=map(H,B)
                at_inf=any(c!=0 for c in minors(b))
                polys=minors([C([x,y]) for x,y in zip(a,b)])
                gg=reduce(lambda a,b:a.gcd(b),polys)
                if gg.is_one() and at_inf:
                    continue
                residual.append((str(u),str(v),str(gg),at_inf))
            else:
                residual.append((str(u),str(v),len(B)))
    assert sum(record.values())==len(roots)**2 and not residual
    print("prime",p,"quotient gcd degree",extra.degree(),"splitting extension",deg,
          "root count",len(roots),"kernel dimensions",sorted(record.items()),
          "remaining exact pair filters",residual,flush=True)
print("OK: all 162 paid prime characteristics below 1000 excluded for weak-five quartic")
