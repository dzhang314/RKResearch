
"""Exact rational 8-row front with one grade-five discrepancy direction."""
from fractions import Fraction as Q
from functools import cache
from math import prod
import sympy as S
from functools import cache
from fractions import Fraction as Q
@cache
def size(t):
    return 1+sum(map(size,t))
@cache
def tree_levels(maxsize):
    pool,levels=[],[()]
    for d in range(1,maxsize+1):
        found=[]
        def forests(n,k=0,node=()):
            if n==0:
                found.append(node)
                return
            for i in range(k,len(pool)):
                e,t=pool[i]
                if e>n:break
                forests(n-e,i,node+(t,))
        forests(d-1)
        assert len(found)==len(set(found))
        levels.append(tuple(found))
        pool.extend((d,t)for t in found)
    return tuple(levels)
def solve(A,B):
    n=len(A)
    C=[list(map(Q,a))+list(map(Q,b))for a,b in zip(A,B,strict=True)]
    for i in range(n):
        k=next(k for k in range(i,n)if C[k][i])
        C[i],C[k]=C[k],C[i]
        z=C[i][i]; C[i]=[a/z for a in C[i]]
        for k in range(n):
            if i==k:continue
            z=C[k][i]; C[k]=[a-z*b for a,b in zip(C[k],C[i],strict=True)]
    return [c[n:]for c in C]
Ssz=size
levels=tree_levels(8)
X=S.symbols('X')
K=X*(X-S.Rational(1,2))*(X-1)
JK=S.integrate(K,(X,0,X))
def mon(n):return [Q(j==n)for j in range(5)]
a0=[list(map(Q,a.split()))for a in ('','1/5','3/40 9/40','3/10 -9/10 6/5','-11/54 5/2 -70/27 35/27','1631/55296 175/512 575/13824 44275/110592 253/4096')]
b0=list(map(Q,'37/378 0 250/621 125/594 0 512/1771'.split()))
c0=list(map(sum,a0));eye=lambda i,n:[Q(j==i)for j in range(n)]
rhs=[eye(0,7),eye(6,7),b0+[Q(0)],[q*x for q,x in zip(b0,c0)]+[Q(0)]]
MM=lambda n:[[Q(j==0)for j in range(n)], [Q(1)]*n,[Q(1,j+1)for j in range(n)],[Q(1,j+2)for j in range(n)]]
D3=solve(MM(4),rhs)
a0=a0+[b0]+[[sum(v*Q(1,2)**(j+1)/(j+1)for j,v in enumerate(col))for col in zip(*D3)]]
D4=solve(MM(5)+[[Q(1,2)**j for j in range(5)]],[row+[Q(0)]for row in rhs]+[eye(7,8)])
def ip(p,r):return sum(v*r**(j+1)/(j+1)for j,v in enumerate(p))
def pv(p,r):return sum(v*r**j for j,v in enumerate(p))
for v,j in ((Q(0),0),(Q(1,2),7),(Q(1),6)):
    ww=list(zip(*D4))
    assert [pv(p,v)for p in ww]==eye(j,8)
    assert [ip(p,v)for p in ww]==a0[j]+[Q(0)]*(8-j)
@cache
def F(t):
    branches=[[Ssz(u)*sum(a*p for a,p in zip(row,F(u)[:i],strict=True))for i,row in enumerate(a0)]for u in t]
    return [prod((C[i]for C in branches),start=Q(1))for i in range(8)]
def pF(t):return sum(sum(v*f for v,f in zip(D,F(t),strict=True))*X**j for j,D in enumerate(D4))
for d in range(1,6):
    for t in levels[d]:
        assert sum(z*p for z,p in zip(b0,F(t)[:6],strict=True))==Q(1,d)
@cache
def delt(t):return S.Poly(X**(Ssz(t)-1)-pF(t),X)
cuts=[]
for d in range(1,6):
    for t in levels[d]:
        h=delt(t)
        if d<5:assert h.is_zero
        else:
            cc,rem=S.div(h,S.Poly(K,X))
            assert rem.is_zero and cc.degree()<=0
            cuts.append((t,cc.nth(0)))
assert any(z!=0 for _,z in cuts)
print('size-5 exact anchored coefficients',cuts)
hs=[]
for t in levels[6]:
    h=X**5-pF(t)
    if len(t)==1:
        u=t[0]
        h-=5*S.div(delt(u),S.Poly(K,X))[0].nth(0)*JK
    quo,rem=S.div(S.Poly(h,X),S.Poly(K,X))
    assert rem.is_zero and quo.degree()<=2
    hs.append([quo.nth(i)for i in range(3)])
assert S.Matrix(hs).rank()==3
print('exact size-6 anchored polynomial quotient dimension',S.Matrix(hs).rank(),'plus B K')
P6=S.legendre(6,2*X-1)
P6=P6/S.Poly(P6,X).LC()
M=S.integrate(P6**2,(X,0,1))
assert S.integrate(X*P6**2,(X,0,1))==M/2
assert S.Poly(P6,X).nth(5)==-3
print('shifted monic Gauss degree-six norm',M,flush=True)

# Old-only support witnesses for the flexible six-active-output inlet.
# Formal helper columns, in chronological grade order:
# E, C E, C^2 E, G_0,G_1,G_2,G_Z, C G_0,C G_1,C G_2,C G_Z.
x=list(map(sum,a0))
alpha=dict(cuts)
def e6(t):
    z=5*alpha[t[0]]if len(t)==1 else Q(0)
    q,rem=S.div(S.Poly(X**5-pF(t)-z*JK,X),S.Poly(K,X))
    assert rem.is_zero and q.degree()<=2
    return [q.nth(j)for j in range(3)]+[z]


M6=S.Matrix([e6(t)for t in levels[6]])
ids=(0,3,5,11)
assert M6[list(ids),:].det()==S.Rational(27,2560)
assert M6.rank()==4
print('four lifted grade-six directions and selected minor',ids,M6[list(ids),:].det())
J=lambda p:S.integrate(p,(X,0,X))
assert S.expand(J(X*K)+J(J(K))-X*J(K))==0
assert (J(X*K)+J(J(K))).subs(X,1)==0
assert JK.subs(X,1)==0
t6=((),)*5
assert F((t6,))[6]-1==S.Rational(-1,160)
assert P6.subs(X,0)==S.Rational(1,924)
assert P6.subs(X,1)==S.Rational(1,924)
assert [S.integrate(P6*X**j,(X,0,1))for j in range(6)]==[0]*6
K5=sum((2*j+1)*S.legendre(j,2*X-1)for j in range(6))
assert [S.integrate(K5*X**j,(X,0,1))for j in range(6)]==[1]*6
assert K5.subs(X,0)==-6
print('exact polynomial identities, endpoint defect and evaluation kernel pass',flush=True)

assert S.expand(J(X**2*K)+J(J(K))-X*(2*X+1)*J(K)/3)==0
assert (J(X**2*K)+J(J(K))).subs(X,1)==0
print('both exact ten-output ratios',S.factor(J(X*K)+J(J(K))),S.factor(J(X**2*K)+J(J(K))),flush=True)
