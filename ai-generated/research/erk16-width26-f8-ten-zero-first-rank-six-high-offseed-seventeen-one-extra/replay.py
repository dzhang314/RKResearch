#!/usr/bin/env python3
"""Exact right certificates for low-degree Lobatto complements."""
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




def weight_x(n):
    L=[(-1)**(n-k)*comb(n,k)*comb(n+1+k,n) for k in range(n+1)]
    return fmpq_poly(L)/L[-1]
X7=weight_x(7)
for k in range(7):assert sum(v/(i+k+2) for i,v in enumerate(X7.coeffs()))==0
x7=R([mod(c) for c in X7.coeffs()])
for d,e,expected in ((3,0,[2207,3358]),(2,1,[1744,1322])):
  assert eval_norm(x7,d,e)==expected
  print(f"fixed weight X, d={d}, e={e}: residues {expected}",flush=True)
for d,e,expected in ((3,0,[3841,2817]),(2,1,[3684,1386])):
  assert eval_norm(K[6],d,e)==expected
  print(f"fixed weight X(1-X), d={d}, e={e}: residues {expected}",flush=True)
for d,e in ((4,0),(3,1)):
  D=(2*d+e)*comb(6,d)
  xs=[];Y=[[],[]]
  for t in range(p):
    vals=eval_norm(K[7]+t*K[6],d,e)
    if vals is None:continue
    xs.append(t)
    for i,z in enumerate(vals):Y[i].append(z)
    if len(xs)==D+1:break
  assert len(xs)==D+1
  U,V=[interpolate(xs,y) for y in Y]
  assert U.degree()==V.degree()==D and U.gcd(V)==1
  print(f"moving weight X(1-X), d={d}, e={e}: both degrees {D}; residue gcd 1",flush=True)
