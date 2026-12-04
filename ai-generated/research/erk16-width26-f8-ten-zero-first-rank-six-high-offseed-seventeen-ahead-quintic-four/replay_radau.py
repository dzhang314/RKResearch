#!/usr/bin/env python3
"""Exact degree-eight Legendre and mixed Radau norm certificates."""
from itertools import combinations
from math import comb, lcm
from flint import fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p = 4001
R = fmpz_mod_poly_ctx(p)
def monic_weight_x(n):
    # Shifted Jacobi P_n^(0,1)(2X-1), via explicit Rodrigues expansion:
    # X^{-1}/n! times d^n/dX^n[X^{n+1}(X-1)^n].
    L=[(-1)**(n-k)*comb(n,k)*comb(n+1+k,n) for k in range(n+1)]
    return fmpq_poly(L)/L[-1]
def mirror(Q):
    Z=fmpq_poly([1,-1])
    return (-1)**Q.degree()*Q(Z)
Kq={j:mirror(monic_weight_x(j)) for j in (7,8)}
def mod(x):
    return int(x.p)*pow(int(x.q),-1,p) % p
K = {j: R([mod(x) for x in f.coeffs()]) for j,f in Kq.items()}
contexts = {}
def roots(P):
    _, fac = P.factor()
    if any(e != 1 for _, e in fac):
        return None
    deg = lcm(*(f.degree() for f, e in fac))
    if deg not in contexts:
        fc = fq_default_ctx(p, deg)
        contexts[deg] = (fc, fq_default_poly_ctx(fc))
    F, FP = contexts[deg]
    rr = [(a, m) for a, m in FP([int(v) for v in P.coeffs()]).roots()]
    assert len(rr) == P.degree() and all(m == 1 for a, m in rr)
    return F, FP, [a for a, m in rr]

def base_field(a):
    vals = [int(v) for v in a.to_list()]
    assert all(v == 0 for v in vals[1:])
    return vals[0] if vals else 0

def interpolate(xs,ys):
    X=R.gen()
    h,basis=R.zero(),R.one()
    for x,y in zip(xs,ys):
        a=(y-int(h(x)))*pow(int(basis(x)),-1,p)%p
        h+=a*basis
        basis*=X-x
    return h



def eval_norm(P,d,e):
  ans=roots(P)
  if ans is None:return None
  F,FP,rr=ans
  A,B=F.one(),F.one()
  for i,b in enumerate(rr):
    choices=[j for j in range(len(rr)) if i!=j]
    L=[FP([b-rr[j],1-b]) for j in range(len(rr))]
    F0=FP([b,1-b])**e
    for S in combinations(choices,d):
      H=F0
      for j in S:H*=L[j]
      C=H.coeffs()
      A*=sum((z*pow((j+1)*(j+2),-1,p) for j,z in enumerate(C)),F.zero())
      B*=sum((2*z*pow((j+1)*(j+2)*(j+3),-1,p) for j,z in enumerate(C)),F.zero())
  return [base_field(A),base_field(B)]

assert fmpz(p).is_prime()
for n,Q in Kq.items():
    assert Q.degree()==n and Q[n]==1
    for k in range(n):assert sum(v/((i+k+1)*(i+k+2)) for i,v in enumerate(Q.coeffs()))==0



def lef(P,d):
  ans=roots(P)
  if ans is None:return None
  F,FP,rr=ans
  U=F.one()
  for i,a in enumerate(rr):
    L=[FP([-r,a]) for r in rr]
    for S in combinations([j for j in range(len(rr)) if j!=i],d):
      J=FP.one()
      for j in S:J*=L[j]
      U*=sum((z*pow(j+2,-1,p) for j,z in enumerate(J.coeffs())),F.zero())
  return base_field(U)
def monic_legendre(n):
    L=[(-1)**(n-k)*comb(n,k)*comb(n+k,n) for k in range(n+1)]
    return fmpq_poly(L)/L[-1]
P0=monic_legendre(8)
for k in range(8):assert sum(c/(j+k+1) for j,c in enumerate(P0.coeffs()))==0
p0=R([mod(x) for x in P0.coeffs()])
assert eval_norm(p0,5,0)==[1275,2480]
print("fixed Legendre degree 8: quintic right norms 1275 and 2480",flush=True)
for rd in (5,6):
  d=5;D=210
  Xs=[]; Y=[[],[]]
  for t in range(p):
    P=K[8]+t*K[7]
    U=lef(P,d)
    if U is None:continue
    V=eval_norm(P,rd,0)[0]
    Xs.append(t);Y[0].append(U);Y[1].append(V)
    if len(Xs)==D+1:break
  Vdeg=2*rd*comb(7,rd)
  U=interpolate(Xs,Y[0])
  V=interpolate(Xs[:Vdeg+1],Y[1][:Vdeg+1])
  assert all(int(V(x))==y for x,y in zip(Xs,Y[1]))
  assert U.degree()==D and V.degree()==Vdeg and U.gcd(V)==1
  print(f"mixed Radau d_left=5, d_right={rd}: exact degrees {D}, {Vdeg}, residue gcd 1",flush=True)
