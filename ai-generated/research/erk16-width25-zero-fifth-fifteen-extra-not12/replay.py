#!/usr/bin/env python3
"""Fraction-free two-provider calibration and exact Jacobi veto."""
from math import lcm

import sympy as sp
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

P = 103


def main():
    r,s=sp.symbols("r s")
    q=sp.Rational
    z=sp.symbols("z")
    assert sp.integrate((z-q(1,2))**2*z*z*(1-z)**2,(z,0,1))==q(1,840)

    def m(j):
        return q(1,j+4)-(r+s)*q(1,j+3)+r*s*q(1,j+2)

    G=sp.Matrix(3,3,lambda i,j:m(i+j))
    D=sp.expand(G.det())
    adj=G.adjugate().applyfunc(sp.expand)

    def ant_w(j,t):
        return t**(j+4)*q(1,j+4)-(r+s)*t**(j+3)*q(1,j+3)+r*s*t**(j+2)*q(1,j+2)

    coeff={t:[sp.expand(a) for a in adj*sp.Matrix([ant_w(j,t) for j in range(3)])] for t in (r,s)}

    def E(t,k):
        return t**(k+1)*q(1,k+1)*D-sum(q(1,j+k+1)*a for j,a in enumerate(coeff[t]))

    def Z(t):
        return coeff[t][2]

    def primal(t):
        h3=(r+s)*(r*r+s*s)
        h4=r**4+r**3*s+r*r*s*s+r*s**3+s**4
        return sp.expand(E(t,6)+r*s*h3*E(t,1)-h4*E(t,2))

    def ev(t,b):
        return sum(a*b**j for j,a in enumerate(coeff[t]))

    def primitive_quotient(f,divisor):
        a,b=sp.div(sp.Poly(f,r,s),sp.Poly(divisor,r,s))
        assert b.is_zero
        g=a.clear_denoms()[1].primitive()[1]
        c=sp.Rational(a.LC(),g.LC())
        assert int(c.p)%P!=0 and int(c.q)%P!=0
        return g.as_expr()

    top_f=(r*E(r,1)-E(r,2))*ev(s,s)-(r*E(s,1)-E(s,2))*ev(r,s)
    top_b=Z(r)*primal(s)-Z(s)*primal(r)
    A=primitive_quotient(top_f,r**3*s**2*(r-s)**2*D)
    B=primitive_quotient(top_b,r**3*s**3*(r-1)**2*(r-s)**3*(s-1)**2*D)
    assert B==70*r*r*s*s-84*r*r*s+28*r*r-84*r*s*s+112*r*s-40*r+28*s*s-40*s+15
    a2=14*s*s-14*s+3
    a4=98*r**4-224*r**3+189*r*r-70*r+10
    g2=5*r*r-6*r+2
    g10=1248520*r**10-8478960*r**9+25327120*r**8-43911784*r**7+49089138*r**6-37115260*r**5+19302115*r**4-6846000*r**3+1591000*r*r-219600*r+13725
    assert A.subs(r,1).expand()==a2 and A.subs(s,1).expand()==a4
    res=sp.resultant(A,B,s)
    assert sp.expand(res-784*g2*a4*g10)==0
    assert sp.Poly(B,s).coeff_monomial(s*s).expand()==sp.expand(14*g2)
    ds=sp.Poly(B,s).coeff_monomial(s)
    assert sp.rem(ds-q(8,5)*(7*r-4),g2,r)==0
    assert g2.subs(r,q(4,7))==q(10,49)

    def red(f,var):
        data=sp.Poly(f,var).all_coeffs()[::-1]
        return nmod_poly([int(a.p)*pow(int(a.q),-1,P)%P for a in data],P)

    R=red(res,r)
    assert R.degree()==16 and R.gcd(R.derivative()).is_one()
    assert red(g2,r).degree()==2 and red(a4,r).degree()==4 and red(g10,r).degree()==10
    assert red(g2,r).gcd(red(7*r-4,r)).is_one()

    X=fmpq_poly([0,1]); W=X*(1-X); H=W**8
    for _ in range(7):
        H=H.derivative()
    Jac,rem=divmod(H,W)
    assert rem.is_zero() and Jac.degree()==7
    Jac/=Jac[7]
    Aterms,Bterms,Dterms,Zr,Zs=[sp.Poly(f,r,s).terms() for f in (A,B,D,Z(r),Z(s))]

    def at(terms,rr,ss,K,F):
        return sum((F(int(c.p))*rr**i*ss**j/F(int(c.q)) for (i,j),c in terms),K(0))

    counts={"generic":0,"shared_s":0,"shared_r":0}
    def check(K,F,x,rr,ss,kind):
        assert at(Dterms,rr,ss,K,F)!=0
        za,zb=at(Zr,rr,ss,K,F),at(Zs,rr,ss,K,F)
        J=K([F(int(c.numerator))/F(int(c.denominator)) for c in Jac])
        roots=J.roots()
        assert len(roots)==7
        for xi,m in roots:
            assert m==1 and xi!=0 and xi!=1
            Q,b=divmod((1-x)*J,x-xi)
            assert b.is_zero()
            assert za*Q(1-(1-xi)*ss)-zb*Q(1-(1-xi)*rr)!=0
            counts[kind]+=1

    dims=[]
    for h,e in R.factor()[1]:
        assert e==1
        F=fq_default_ctx(P,lcm(4,h.degree()),"w")
        K=fq_default_poly_ctx(F); x=K.gen()
        roots=K([int(a) for a in h]).roots()
        assert len(roots)==h.degree()
        for rr,m in roots:
            assert m==1
            d=at(Aterms,rr,x,K,F).gcd(at(Bterms,rr,x,K,F))
            assert d.degree() in (0,1)
            dims.append(d.degree())
            for ss,m in d.roots():
                assert m==1
                check(K,F,x,rr,ss,"generic")
    assert sorted(dims)==[0]*2+[1]*14

    F=fq_default_ctx(P,12,"w"); K=fq_default_poly_ctx(F); x=K.gen()
    sr=K([int(a) for a in red(a4,r)]).roots()
    rs=K([int(a) for a in red(a2,s)]).roots()
    assert len(sr)==4 and len(rs)==2
    for rr,m in sr:
        assert m==1
        check(K,F,x,rr,F(1),"shared_s")
    for ss,m in rs:
        assert m==1
        check(K,F,x,F(1),ss,"shared_r")
    assert counts=={"generic":98,"shared_s":28,"shared_r":14}
    print("fraction-free pair gates, exact resultant degrees 2+4+10 and paid specialization")
    print("140 nonzero top-coefficient Jacobi gates: 98 unshared, 28 s=1, 14 r=1")


if __name__=="__main__":
    main()
