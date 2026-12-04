#!/usr/bin/env python3
"""Exact mixed weight-X norms after a physically compensated zero unit pool."""
from itertools import combinations, permutations
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p = 4001
R = fmpz_mod_poly_ctx(p)
def monic_weight_x(n):
    # Shifted Jacobi P_n^(0,1)(2X-1), via explicit Rodrigues expansion:
    # X^{-1}/n! times d^n/dX^n[X^{n+1}(X-1)^n].
    L=[(-1)**(n-k)*comb(n,k)*comb(n+1+k,n) for k in range(n+1)]
    return fmpq_poly(L)/L[-1]
def monic_weight_x_1mx(n):
    Q=monic_weight_x(n+1)
    # Christoffel transformation at 1 of weight X.
    M=monic_weight_x(n)
    V=Q-(Q(1)/M(1))*M
    R,rem=divmod(V,fmpq_poly([-1,1]))
    assert not rem
    return R
Kq={j:monic_weight_x_1mx(j) for j in (6,7)}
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
    for k in range(n):assert sum(v/((i+k+2)*(i+k+3)) for i,v in enumerate(Q.coeffs()))==0





def wX(n):
    L=[(-1)**(n-k)*comb(n,k)*comb(n+1+k,n) for k in range(n+1)]
    return fmpq_poly(L)/L[-1]
def left(P,d):
    ans=roots(P)
    if ans is None:return None
    F,FP,rr=ans
    z=F.one()
    for i,a in enumerate(rr):
        W=[FP([-r,a]) for r in rr]
        for S in combinations([j for j in range(len(rr)) if i!=j],d):
            ff=FP.one()
            for j in S:ff*=W[j]
            z*=sum((v*pow(j+2,-1,p) for j,v in enumerate(ff.coeffs())),F.zero())
    return base_field(z)

Wx={n:wX(n) for n in (7,8)}
for n,P in Wx.items():
    for k in range(n):assert sum(c/(j+k+2) for j,c in enumerate(P.coeffs()))==0
Kx={n:R([mod(c) for c in P.coeffs()]) for n,P in Wx.items()}
for d,e in ((5,0),(4,1)):
    D0=2*d*comb(7,d); D1=(2*d+e)*comb(7,d)
    xs=[]; Y=[[],[]]
    for t in range(p):
        P=Kx[8]+t*Kx[7]
        A=left(P,d)
        if A is None:continue
        C=eval_norm(P,d,e)[0]
        xs.append(t)
        Y[0].append(A);Y[1].append(C)
        if len(xs)==max(D0,D1)+1:break
    assert len(xs)==max(D0,D1)+1
    U=interpolate(xs[:D0+1],Y[0][:D0+1]);V=interpolate(xs[:D1+1],Y[1][:D1+1])
    G=U.gcd(V)
    assert U.degree()==D0 and V.degree()==D1 and G==1
    print(f"pure unit quintic, d={d}, e={e}: degrees {D0}, {D1}; residue gcd 1",flush=True)
