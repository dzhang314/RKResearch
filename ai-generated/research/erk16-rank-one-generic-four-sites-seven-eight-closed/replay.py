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
p=shifted_x(7); q=shifted_x(8)
for n,f in [(7,p),(8,q)]:
    assert f[-1]==1
    assert all(sum(v/F(i+j+2) for i,v in enumerate(f))==0 for j in range(n))
eta=sum(q)/sum(p)
r=[*q]
for j,c in enumerate(p):r[j]-=eta*c
b=[F(0)]*len(p);b[-1]=r[-1]
for j in range(len(p)-2,-1,-1): b[j]=r[j+1]+b[j+1]
assert r[0]+b[0]==0
assert b[-1]==1
assert all(sum(v*(F(1,i+j+2)-F(1,i+j+3)) for i,v in enumerate(b))==0
           for j in range(7))
D=lcm(*(v.denominator for v in [*p,*b]))
p=Z([int(v*D) for v in p]); b=Z([int(v*D) for v in b])
z=lambda:Z(0)
gt=[p*b[j]-b*p[j] for j in range(8)]
k=[z() for j in range(7)]; k[6]=gt[7]
for j in range(5,-1,-1): k[j]=gt[j+1]+X*k[j+1]
assert gt[0]+X*k[0]==0
D=k[6]
assert D.degree()==6 and max(f.degree() for f in k)==6
A=[[z() for j in range(6)] for i in range(6)]
for i in range(1,6): A[i][i-1]=D
for i in range(6): A[i][5]=-k[i]
I=list(combinations(range(6),4))
perms=list(permutations(range(4)))
sig=lambda perm:(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
def compound(R,C):
    T=[z() for i in range(5)]
    for v in perms:
        vals=[(int(R[j]==C[v[j]]),A[R[j]][C[v[j]]]) for j in range(4)]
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
G=[]
for j in range(2):
    L=lcm(*(j+i+2 for i in range(5))); XD=D*X
    T=[(-1)**i * (L//(j+6-i)) * XD**(4-i) for i in range(5)]
    f=det([[sum(e*t for e,t in zip(q,T)) for q in row] for row in E])
    assert f.degree()==420
    primitive,rem=divmod(D,Z(D.content()))
    assert rem==0
    f,rem=divmod(f,primitive**50)
    assert rem==0 and f.degree()==120 and f.gcd(primitive).degree()==0
    G.append(f)
assert G[0].gcd(G[1]).degree()==0
print("degree-eight double-left: exact 420 degrees, cleared 120, constant gcd")

from flint import nmod_poly,nmod_mpoly_ctx
from math import isqrt
mod=65521
assert all(mod%d for d in range(2,isqrt(mod)+1))
left=nmod_poly([int(t)%mod for t in G[0].coeffs()],mod)
assert left.degree()==120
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
       for j in range(i+1)) for i in range(5)]
right=sum(v*w for v,w in zip(M,W))
RC=Jc.resultant(right,'c')
RB=K_b.resultant(RC,'b')
assert RB.degrees()==(444,0,0)
rb=[0]*445
for (z0,z1,z2),t in RB.to_dict().items():
    assert z1==0 and z2==0
    rb[z0]=int(t)
assert left.gcd(nmod_poly(rb,mod)).degree()==0
print("degree-eight left/right: degree-120 residue left, degree-444 projected right, constant gcd")

p0=1237
assert all(p0%d for d in range(2,isqrt(p0)+1))
f0=[1,-27,225,-825,1485,-1287,429]
assert all(sum(F(t,i+j+2)-F(t,i+j+3)
               for i,t in enumerate(f0))==0 for j in range(6))
roots=[x for x in range(p0) if sum(t*pow(x,i,p0)
       for i,t in enumerate(f0))%p0==0]
assert roots==[184,435,507,731,803,1054]
n0=0
for rootsM in combinations(roots,3):
    M=nmod_poly([1],p0)
    for x in rootsM:M*=nmod_poly([-x,1],p0)
    for aa in roots:
        if aa in rootsM:continue
        assert sum(int(t)*pow(aa,i+2,p0)*pow(i+2,-1,p0)
                   for i,t in enumerate(M.coeffs()))%p0!=0
        n0+=1
assert n0==60
print("degree-seven fixed first primitives:",n0)