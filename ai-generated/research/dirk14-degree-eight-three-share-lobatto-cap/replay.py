from itertools import permutations
import sympy as S
from flint import arb,ctx
ctx.dps=176
Q=S.Rational;Z,O=arb(0),arb(1)
def bb(p):
 q=Q(p);return arb(int(q.p))/int(q.q)
def nz(a):assert 0 not in a;return a
def pp(a,x):return sum((v*x**j for j,v in enumerate(a)),start=Z)
def box(a,b):return bb((a+b)/2)+arb(0,bb((b-a)/2).upper())
def solve(M,b):
 L=[list(r)+[q]for r,q in zip(M,b,strict=True)]
 for j in range(len(M)):
  i=next(i for i in range(j,len(M))if 0 not in L[i][j])
  L[j],L[i]=L[i],L[j]
  a=nz(L[j][j]);L[j]=[z/a for z in L[j]]
  for i in range(len(M)):
   if i!=j:
    a=L[i][j];L[i]=[x-a*y for x,y in zip(L[i],L[j],strict=True)]
 return [L[-1]for L in L]
t=S.Symbol("T")
P=[bb(x)for x in reversed(S.Poly(S.jacobi(6,1,1,2*t-1),t).monic().all_coeffs())]
D=[i*w for i,w in enumerate(P)if i]
intervals=[(".06412992",".06412994"),(".20414990",".20414992"),(".39535038",".39535041"),
           (".60464960",".60464962"),(".79585008",".79585010"),(".93587006",".93587008")]
R=[]
for L,H in intervals:
 lo,hi=map(Q,(L,H));nz(pp(D,box(lo,hi)))
 p=O if nz(pp(P,bb(lo)))>0 else -O
 assert p*nz(pp(P,bb(hi)))<0
 while hi-lo>Q(1,10**120):
  m=(lo+hi)/2
  if p*nz(pp(P,bb(m)))>0:lo=m
  else:hi=m
 R.append(box(lo,hi))
F=lambda a,b,z:3*z*z-5*(a+b)*z+10*a*b
f0=[abs(nz(F(a,b,z))).lower()for a,b,z in permutations(R,3)]
assert len(f0)==120 and min(f0)>bb(".0387")
print("All six J6 roots isolated; all 120 original distinct two-source cases strictly fail.")
G=[]
for s,t,u,y in permutations(R,4):
 h=[a*(a-y)/nz(F(b,c,y))for a,b,c in ((s,t,u),(t,s,u),(u,s,t))]
 assert all(nz(x)for x in h)
 C=s**3/nz(6*h[0])
 at,dt=solve([[s,t],[s*s,t*t]],[t*t/2,t**3/3+C*h[1]])
 l=(u-s)/nz(t-s)
 d3s=s**4/4/h[0]
 d3t=(at*s**3+dt*t**3-t**4/4)/h[1]
 A=solve([[a**j for a in (s,t,u)]for j in (1,2,3)],
         [u*u/2,u**3/3+C*h[2],u**4/4+h[2]*(d3s+l*(d3t-d3s))])
 hs=s/2
 ht=(at*h[0]+dt*h[1])/h[1]
 g=sum((p*h0 for p,h0 in zip(A,h,strict=True)),start=Z)/h[2]-(hs+l*(ht-hs))
 G.append(abs(nz(g)).lower())
assert len(G)==360 and min(G)>bb("2.19e-5")
print("All 360 original ordered three-share head comparisons strictly fail after the exact amplitude cancellation.")
