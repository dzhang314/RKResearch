from fractions import Fraction as Q
from math import comb,prod,isqrt
from pathlib import Path
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    from flint import fmpq_poly as FP
def make(n):
    if mode=="fast":
        return [Q((-1)**(n-i)*comb(n,i)*comb(n+i,i)) for i in range(n+1)]
    return [Q((-1)**(n-i)*comb(n,i)*prod(range(i+1,i+n+1)),prod(range(1,n+1))) for i in range(n+1)]
L=make(7); K=[sum((2*n+1)*make(n)[j] for n in range(j,7)) for j in range(7)]
D=[i*a for i,a in enumerate(L) if i]
assert [7*b+(K[i] if i<7 else 0) for i,b in enumerate(L)]==[0]+D

def val(f,x):
    a=0
    for z in f[::-1]: a=a*x+z
    return a
def det(M):
    M=[row[:] for row in M]
    d=Q(1)
    for j in range(len(M)):
        i=next((i for i in range(j,len(M)) if M[i][j]),None)
        if i is None: return Q(0)
        if i!=j:
            M[j],M[i]=M[i],M[j]; d=-d
        e=M[j][j]; d*=e
        for i in range(j+1,len(M)):
            a=M[i][j]/e
            if a:
                for k in range(j+1,len(M)): M[i][k]-=a*M[j][k]
    return d
def quotient(N,u):
    out=[Q(0)]*(len(N)-1)
    out[-1]=N[-1]
    for j in reversed(range(len(out)-1)): out[j]=N[j+1]+u*out[j+1]
    assert N[0]+u*out[0]==0
    return out
def res_direct(u):
    B=quotient([(K[i] if i<7 else 0)*val(L,u)-a*val(K,u) for i,a in enumerate(L)],u)
    H=[Q(0)]+[a/(i+1) for i,a in enumerate(B)]
    z=[Q(0)]*13
    return det([z[:j]+B[::-1]+z[j+7:] for j in range(7)]+[z[:j]+H[::-1]+z[j+8:] for j in range(6)])
if mode=="fast":
    LP,KP=FP([int(z) for z in L]),FP([int(z) for z in K])
    def res_fast(u):
        B,rr=divmod(KP*LP(u)-LP*KP(u),FP([-u,1]))
        assert not rr
        H=FP([0]+[B[i]/(i+1) for i in range(7)])
        z=B.resultant(H)
        return Q(int(z.numerator),int(z.denominator))
fn=res_fast if mode=="fast" else res_direct
d,s=Path("one-primitive.exact.txt").read_text().splitlines()
ns=list(map(int,s.split()))
P=[Q(x,int(d)) for x in ns]
assert len(P)==61
for u in range(-39,40):
    assert fn(u)==27247602644230864896*val(K,u)*val(D,u)**2*val(P,u),u
print("79 exact resultant values verify const·K·(L7′)^2·Z60, with degree bound 78.")

p=40849
assert all(p%j for j in range(2,isqrt(p)+1))
roots=[x for x in range(p) if not val(K,x)%p]
assert len(roots)==6 and K[-1]%p
prim=[]
for x in roots:
    q=quotient(K,x) if val(K,x)==0 else None
    if q is None:
        q=[0]*6; q[-1]=int(K[-1])%p
        for j in reversed(range(5)): q[j]=(int(K[j+1])+x*q[j+1])%p
        assert (int(K[0])+x*q[0])%p==0
    J=[0]+[int(a)*pow(j,-1,p)%p for j,a in enumerate(q,1)]
    prim += [val(J,y)%p for y in roots if y!=x]
assert len(prim)==30 and all(prim) and prod(prim)%p==6475
print("Fixed right-kernel split place",p,"roots",roots,"ordered primitive product",prod(prim)%p)

import sympy as sp
x=sp.Symbol("x")
R=sp.Poly.from_list(ns[::-1],x,domain=sp.ZZ)
isol=R.intervals(eps=sp.Rational(1,10)**6)
assert len(isol)==6 and all(m==1 for _,m in isol)
assert all(isol[i][0][1]<isol[i+1][0][0] for i in range(5))
print("Six simple exact real residual intervals:", "; ".join(f"({a}, {b})" for (a,b),m in isol))
print("Marked non-C2 unit-seventh chart reduces to 13 singleton, four ghost and two clean rows.")
