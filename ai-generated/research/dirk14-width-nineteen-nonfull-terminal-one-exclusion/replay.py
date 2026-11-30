#!/usr/bin/env python3
"""Rational polynomial identities and fixed all-conjugates split-place checks."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, isqrt, prod

def add(p,q):
    out=[(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0)
            for i in range(max(len(p),len(q)))]
    while out and out[-1]==0: out.pop()
    return out
def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return out
def scale(p,c): return [c*a for a in p]
def J(p): return [0]+[Q(a,k+1) for k,a in enumerate(p)]
def shifted(n):
    return [(-1)**(n-k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
def nodal(S):
    out=[1]
    for a in S: out=mul(out,[-a,1])
    return out
def at(p,x):
    out=0
    for a in reversed(p): out=out*x+a
    return out
def reflect(p):
    out=[]
    for a in reversed(p): out=add(mul(out,[1,-1]) if out else [],[a])
    return out

L6,L7=shifted(6),shifted(7)
D=[Q(k*a,56) for k,a in enumerate(L7) if k]
assert D==[1,-27,225,-825,1485,-1287,429]
assert D==reflect(D) and at(D,0)==at(D,1)==1
assert L6==add(mul([-1,2],L7),scale(mul([0,1,-1],D),16))
for k in range(6): assert at(J([0]*k+mul([0,1,-1],D)),1)==0
print('exact D = L7 prime over 56, reflection, Jacobi tests and H8 identity OK')

H=[[J(mul([0]*k+[-1,1],shifted(j))) for j in (3,4)] for k in (0,1)]
det=add(mul(H[0][0],H[1][1]),scale(mul(H[0][1],H[1][0]),-1))
expected=scale([0]*4+mul(nodal([1]*6),[6,-15,10]),Q(1,9))
assert det==expected
print('universal quartic 3+2 determinant: exact coefficient equality OK')

assert 19-8-6-1==4 and 4>6-3
assert 19-2-8==9 and 9+4==13 and min(r-4 for r in range(7,13))==3
print('local-rank six-label and extra-head-slot bounds OK')

for p,S,want in [
    (131,[4,12,27,105,120,128],(86,127)),
    (1237,[184,435,507,731,803,1054],(943,400)),
]:
    assert not any(p%k==0 for k in range(2,isqrt(p)+1))
    assert len(set(S))==6 and not {0,1}&set(S)
    assert [int(a)%p for a in D]==[429*a%p for a in nodal(S)]
    assert 429%p and 420%p
    def ncut(u,excluded):
        q=nodal([x for x in S if x not in excluded])
        z=at(J([0]+q),u)
        rational_mod=z.numerator*pow(z.denominator,-1,p)%p
        numerator=sum(a*(420//(k+2))*pow(u,k+2,p)
                      for k,a in enumerate(q))%p
        assert numerator==420*rational_mod%p
        return numerator
    I=[ncut(u,{u}) for u in S]
    B=[ncut(u,{u,v}) for u,v in permutations(S,2)]
    assert len(I)==6 and len(B)==30
    assert all(I) and all(B)
    assert (prod(I)%p,prod(B)%p)==want
    print('split prime',p,'6 one-root/30 ordered two-root products',*want)
