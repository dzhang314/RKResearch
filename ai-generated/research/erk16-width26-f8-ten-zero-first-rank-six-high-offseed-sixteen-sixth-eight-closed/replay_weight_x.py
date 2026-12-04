#!/usr/bin/env python3
"""Exact fixed/moving weight-X norms for the original v=1 right cut."""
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
Kq={j:monic_weight_x(j) for j in (7,8)}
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
    LN,RN=F.one(),F.one()
    for i,a in enumerate(rr):
        others=[j for j in range(len(rr)) if j!=i]
        LL=[FP([-x,a]) for x in rr]
        RR=[FP([a-x,1-a]) for x in rr]
        eR=FP([a,1-a])**e
        for chosen in combinations(others,d):
            A=FP.one()
            B=eR
            for j in chosen:
                A*=LL[j]
                B*=RR[j]
            LN*=sum((v*pow(j+2,-1,p) for j,v in enumerate(A.coeffs())),F.zero())
            RN*=sum((v*pow((j+1)*(j+2),-1,p) for j,v in enumerate(B.coeffs())),F.zero())
    return [base_field(LN),base_field(RN)]

assert fmpz(p).is_prime()
for n,Q in Kq.items():
    assert Q.degree()==n and Q[n]==1
    for k in range(n):assert sum(v/(i+k+2) for i,v in enumerate(Q.coeffs()))==0

for e in (0,1):
    fixed_d=5-e
    fixed=eval_norm(K[7],fixed_d,e)
    assert fixed is not None and all(fixed), (e,fixed)
    print(f"v=1, e={e}: fixed-grid left/right each {7*comb(6,fixed_d)} nonzero",flush=True)
    d=6-e
    BL=2*d*comb(7,d)
    BR=(2*d+e)*comb(7,d)
    xs=[]; ys=[[],[]]
    for t in range(p):
        z=eval_norm(K[8]+t*K[7],d,e)
        if z is None:continue
        xs.append(t)
        for j,a in enumerate(z):ys[j].append(a)
        if len(xs)==max(BL,BR)+1:break
    assert len(xs)==max(BL,BR)+1
    U,V=[interpolate(xs[:n+1],w[:n+1]) for n,w in zip((BL,BR),ys)]
    assert U.degree()==BL and V.degree()==BR
    assert U.gcd(V)==1
    print(f"v=1, e={e}: exact degree bounds {(BL,BR)}, residue gcd 1",flush=True)
