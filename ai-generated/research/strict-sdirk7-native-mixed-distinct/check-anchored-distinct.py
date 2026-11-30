#!/usr/bin/env python3
"""Exact anchored four-node seam and single all-distinct determinant."""
import ast
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
import re
import sys

import sympy as s


def main(parent, prime):
    spec = spec_from_file_location("prior", parent/"check-mixed-finite-fibers.py")
    prior = module_from_spec(spec)
    spec.loader.exec_module(prior)
    z,v,beta,advance = prior.z,prior.v,prior.beta,prior.advance
    data = (parent/"SDIRKSevenMixedProjection.lean").read_text()
    raw = re.search(r"def mixedFactor30Coeffs : List ℤ :=\s*(\[[^\]]*\])", data, re.S)
    assert raw is not None
    f = sum(a*z**i for i,a in enumerate(ast.literal_eval(raw.group(1))))
    F = s.Poly(f,z,modulus=prime)
    assert F.degree() == 30
    components = [(p.degree(),e) for p,e in F.factor_list()[1]]
    assert all(e == 1 for _,e in components)

    def res(x):
        return s.Poly.from_dict(
            {ex:int(c.p)*pow(int(c.q),-1,prime)%prime
             for ex,c in s.Poly(x,z,domain=s.QQ).terms()},z,modulus=prime
        ).rem(F)
    zero,one = res(0),res(1)
    def mul(x,y):
        return (x*y).rem(F)
    def unit(x):
        return s.gcd(x,F).degree() == 0
    def inv(x):
        assert unit(x), "zero divisor"
        return s.invert(x,F).rem(F)
    def prod(xs):
        p=one
        for x in xs:
            p=mul(p,x)
        return p
    def p_mul(a,b):
        result=[zero]*(len(a)+len(b)-1)
        for i,ai in enumerate(a):
            for j,bj in enumerate(b):
                result[i+j]+=mul(ai,bj)
        return result
    def nodal(xs):
        p=[one]
        for x in xs:
            p=p_mul(p,[-x,one])
        return p
    def mean(p):
        return sum((mul(b,res(z**i/s.Integer(i+1))) for i,b in enumerate(p)),zero)
    def evaluate(p,x):
        r=zero
        for b in reversed(p):
            r=mul(r,x)+b
        return r

    H=(1,-2,s.Rational(1,2))
    K=(v*v*(v-1),-v*(v-2)*(2*v-1),(v-2)*(v-1)**2/2)
    G=advance(K)
    # Identity of the ordinary arithmetic-phase profile, before residue.
    def exact_eval(poly,y):
        return s.expand(sum(a*y**i for i,a in enumerate(poly)))
    G1,G2,G3=[exact_eval(G,1+i*v) for i in range(3)]
    K1,K2,K3=[exact_eval(K,1+i*v) for i in range(3)]
    kappa=1+2*v-v*v
    assert s.expand(K2-kappa*K1)==0
    assert s.expand(K1*kappa*G3+(kappa*G1-2*G2)*K3)==0
    M0=s.Matrix([[6300,12600,1260,105],[12600,24480,2340,180],
                [1260,2340,210,15],[105,180,15,1]])
    phi=s.Matrix([-v*v*(2*v-1),z*v*(v-1)**2/2,
                  -z*z*(v-2)*(v-1)*(2*v-1)/2,z**3*(v-2)*(2*v*v-6*v+3)/2])
    Z=s.Matrix([-2,z/2,-z*z,z**3])
    qs=prior.coeffs(5040*beta(advance(H),G))
    gs=prior.coeffs(2*(Z.T*M0*phi)[0])
    wedge=lambda i,j:qs[i]*gs[j]-qs[j]*gs[i]
    Delta=res((wedge(3,0)+wedge(2,1))*wedge(3,2)-wedge(3,1)**2)
    N=res(wedge(3,1)*wedge(3,0)-wedge(3,2)*wedge(2,0))
    v0=mul(N,inv(Delta))
    z0=res(z)
    def read(p):
        return evaluate([res(c) for c in reversed(s.Poly(p,v).all_coeffs())],v0)
    assert evaluate([res(c) for c in qs],v0).is_zero
    assert evaluate([res(c) for c in gs],v0).is_zero
    T=read(beta(H,G))
    a=prod([z0,read(beta(H,G,1)),inv(T)])
    c=prod([z0,read(beta(advance(H),K,1)),inv(T)])
    rear=[z0-one-mul(res(i),v0) for i in (2,1,0)]
    fixed=[one,a,c]+rear
    assert all(unit(x-y) for x,y in combinations(fixed,2))

    kp,gp=[list(map(read,name)) for name in [K,G]]
    kap=read(1+2*v-v*v)
    k1=evaluate(kp,one)
    norm=inv(k1)
    L0=-evaluate(gp,one)
    L1=-mul(evaluate(gp,one+v0),inv(kap))
    slope=mul(L1-L0,inv(v0))
    def ell(y):
        return L0+mul(slope,y-one)
    seed=[mul(evaluate(kp,z0-r),norm) for r in rear]
    for r,kr in zip(rear,seed):
        assert (evaluate(gp,z0-r)+mul(ell(z0-r),kr)).is_zero
    ec,gc=ell(z0-c),evaluate(gp,z0-c)
    p2=[res(2),res(-4),one]
    V=[mean(nodal(fixed[:i]+fixed[i+1:])) for i in range(6)]
    W=[mean(p_mul(nodal(fixed[:i]+fixed[i+1:]),p2)) for i in range(6)]
    orig=-W[0]
    A=[w+orig for w in W]
    # Four fixed clock representatives only. No synthetic roots are evaluated.
    h=p_mul([-a,one],p2)
    four=[c]+rear
    omega=[]
    for i,x in enumerate(four):
        others=four[:i]+four[i+1:]
        omega.append(mul(mean(p_mul(h,nodal(others))),inv(prod(x-y for y in others))))
    assert sum((mul(w,evaluate(gp,z0-x)) for w,x in zip(omega,four)),zero).is_zero
    assert sum((prod([omega[1+i],r-c,k]) for i,(r,k) in enumerate(zip(rear,seed))),zero).is_zero
    assert A[2]==prod([c-one,omega[0],prod(c-r for r in rear)])
    for j,r in enumerate(rear):
        assert A[3+j]==prod([r-one,omega[1+j],prod(r-x for x in four if x!=r)])
    lag=[]
    for i,r in enumerate(rear):
        others=rear[:i]+rear[i+1:]
        lag.append(mul(prod(c-y for y in others),inv(prod(r-y for y in others))))
    def Ec(reads):
        return sum((mul(a,b) for a,b in zip(lag,reads)),zero)
    U=[mul(k,A[3+i]) for i,k in enumerate(seed)]
    assert (mul(ec,Ec(U)) + mul(gc,A[2])).is_zero
    alpha=mul(ec,Ec(seed))+gc
    beta0=mul(ec,Ec([mul(k,V[3+i]) for i,k in enumerate(seed)]))+mul(gc,V[2])
    eta=-mul(beta0,inv(alpha))
    Vr=[mul(k,V[3+i]+eta) for i,k in enumerate(seed)]
    B5=mean(nodal(fixed[1:]))
    c1=mean(nodal(fixed))
    front=[B5+mul(c1,r-one)-mul(eta,evaluate(p2,r)) for r in rear]
    determinant=(prod([U[0],Vr[1],front[2]])-prod([U[0],Vr[2],front[1]])
              -prod([U[1],Vr[0],front[2]])+prod([U[1],Vr[2],front[0]])
              +prod([U[2],Vr[0],front[1]])-prod([U[2],Vr[1],front[0]]))
    assert unit(determinant)
    print("p =",prime,"components:",components)
    print("six fixed sites distinct; all actual inverse guards survive")
    print("both shifted paid moments and anchored constant zero")
    print("fourth-read slope and one rear-sample determinant units")


if __name__ == "__main__":
    parent = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/"strict-sdirk7-native-mixed-projection"
    prime=int(sys.argv[2]) if len(sys.argv)>2 else 23
    main(parent,prime)
