#!/usr/bin/env python3
"""Exact characteristic-zero exterior-compound determinants; python-flint 0.9."""
from fractions import Fraction as F
from itertools import combinations,permutations
from math import comb,lcm
from flint import fmpz_poly as Z
X=Z([0,1])
def shifted_x(n):
    leading=comb(2*n+1,n)
    return [F((-1)**(n-k)*comb(n,k)*comb(n+1+k,n),leading) for k in range(n+1)]
def reflected(n):
    p=shifted_x(n)
    return [sum((-1)**(n+k)*comb(j,k)*p[j] for j in range(k,n+1)) for k in range(n+1)]
p=reflected(7); b=reflected(8)
for n,f in [(7,p),(8,b)]:
    assert f[-1]==1
    assert all(sum(v*(F(1,i+j+1)-F(1,i+j+2)) for i,v in enumerate(f))==0 for j in range(n))
D=lcm(*(v.denominator for v in [*p,*b]))
p=Z([int(v*D) for v in p]); b=Z([int(v*D) for v in b])
z=lambda:Z(0)
gt=[p*b[j]-b*p[j] for j in range(9)]
k=[z() for j in range(8)]; k[7]=gt[8]
for j in range(6,-1,-1): k[j]=gt[j+1]+X*k[j+1]
assert gt[0]+X*k[0]==0
D=k[7]
assert D.degree()==7 and max(f.degree() for f in k)==7
A=[[z() for j in range(7)] for i in range(7)]
for i in range(1,7): A[i][i-1]=D
for i in range(7): A[i][6]=-k[i]
I=list(combinations(range(7),5))
perms=list(permutations(range(5)))
sig=lambda perm:(-1)**sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))
def compound(R,C):
    T=[z() for i in range(6)]
    for v in perms:
        vals=[(int(R[j]==C[v[j]]),A[R[j]][C[v[j]]]) for j in range(5)]
        if any(not e and not f for e,f in vals):continue
        t=[Z(sig(v))]
        for e,f in vals:
            u=[z() for j in range(len(t)+1)]
            for j,d in enumerate(t):
                if e:u[j]+=d
                if f:u[j+1]+=d*f
            t=u
        for i,d in enumerate(t): T[i]+=d
    return T
E=[[compound(R,C) for C in I] for R in I]
def det(B):
    s=1; d=Z(1); n=len(B)
    for i in range(n-1):
        if not B[i][i]:
            j=next((j for j in range(i+1,n) if B[j][i]),None)
            if j is None:return z()
            B[i],B[j]=B[j],B[i];s=-s
        a=B[i][i]
        for j in range(i+1,n):
            b=B[j][i]
            for k in range(i+1,n):
                v,r=divmod(a*B[j][k]-b*B[i][k],d)
                assert r==0
                B[j][k]=v
            B[j][i]=z()
        d=a
    return s*B[-1][-1]
j=0
L=lcm(*(i+2 for i in range(6))); XD=D*X
T=[(-1)**i * (L//(7-i)) * XD**(5-i) for i in range(6)]
leftZ=det([[sum(e*t for e,t in zip(q,T)) for q in row] for row in E])
assert leftZ.degree()==840
primitive,rem=divmod(D,Z(D.content()))
assert rem==0
leftZ,rem=divmod(leftZ,primitive**90)
assert rem==0 and leftZ.degree()==210 and leftZ.gcd(primitive).degree()==0
print("silent-origin first-left norm: exact degree 840, cleared D^90, degree 210")

from flint import nmod_poly,nmod_mpoly_ctx
from math import isqrt
mod=65521
assert all(mod%d for d in range(2,isqrt(mod)+1))
left=nmod_poly([int(t)%mod for t in leftZ.coeffs()],mod)
assert left.degree()==210
ctx=nmod_mpoly_ctx.get(('a','b','c'),modulus=mod)
a,b,c=ctx.gens()
as_M=lambda f:sum((int(t)%mod)*a**i for i,t in enumerate(f.coeffs()))
gk=[as_M(f) for f in k]
K_b=sum(t*b**i for i,t in enumerate(gk))
def synthetic(f,r):
    out=[0]*(len(f)-1);out[-1]=f[-1]
    for i in range(len(f)-3,-1,-1):out[i]=f[i+1]+r*out[i+1]
    return out
J=synthetic(gk,b)
Jc=sum(t*c**i for i,t in enumerate(J))
M=synthetic(J,c)
W=[sum(comb(i,j)*b**(i-j)*(1-b)**j*pow((j+1)*(j+2),-1,mod)
       for j in range(i+1)) for i in range(6)]
right=sum(v*w for v,w in zip(M,W))
RC=Jc.resultant(right,'c')
RB=K_b.resultant(RC,'b')
assert RB.degrees()==(749,0,0)
rb=[0]*750
for (z0,z1,z2),t in RB.to_dict().items():
    assert z1==0 and z2==0
    rb[z0]=int(t)
assert left.gcd(nmod_poly(rb,mod)).degree()==0
print("silent-origin left/right: degree-210 residue left, degree-749 projected right, constant gcd")