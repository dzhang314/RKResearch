#!/usr/bin/env python3
"""Exact rational test of the two cofactor numerator divisions (not a tableau)."""
from sympy import Poly,Rational as Q,symbols
from math import prod

X=symbols("X")
P=lambda x:Poly(x,X,domain="QQ")
Z,O,T=P(0),P(1),P(X)
def hull(xs):
    return prod((T-t for t in xs),start=O)
def J(q):
    return q.integrate()
def fit(xs,ys):
    b=Z
    for j,(t,v) in enumerate(zip(xs,ys)):
        s=hull(xs[:j]+xs[j+1:])
        b+=s*(v/s.eval(t))
    return b
def DD(p,t):
    return P(sum(p.nth(k)*X**(k-1-j)*t**j
                 for k in range(1,p.degree()+1) for j in range(k)))
def cof(p):
    return P(sum(p.nth(k)*X**j/(k-j)
                 for k in range(1,p.degree()+1) for j in range(k)))
def in_phys(p,e):
    return P(sum(p.nth(j)*X**j/e**j for j in range(p.degree()+1)))

def test(setup):
    ax,bx,rho,U,eta,old,new=setup
    assert 1<ax<bx and 0<rho<1 and U and eta
    phi=hull([1,ax,bx])
    E=hull(old)
    L=hull(new)
    omega=T*phi*E*L
    S=cof(omega)
    H=[t*U/S.eval(t) for t in old]
    Y=[t/eta for t in old]
    p=fit([0,*Y],[0,*H])
    n=p.nth(6)
    assert n
    M=hull([0,*Y])
    m=(p.nth(5)-n*M.nth(6))/n
    F=n*M-(T-m)*p
    assert F.degree()<=5
    A=fit(old,[J(p).eval(y)/a for y,a in zip(Y,H)])
    C=fit(Y,[-J(F).eval(y)/a for y,a in zip(Y,H)])
    # The live RK flag imposes an additional cubic cap on C. It is not
    # needed for these exact divisions, and is not assumed in the toy data.
    def ell(p):
        q=J(phi*p)
        return (1-rho)*(q.eval(ax)-q.eval(1))-rho*(q.eval(bx)-q.eval(ax))
    den=ell(L)
    assert den>0
    # K(t) = ell(DD_t L)/ell(L), a polynomial in the prospective clock.
    K=P(sum(X**j*sum(L.nth(k)*ell(T**(k-1-j)) for k in range(j+1,4))/den
            for j in range(3)))
    AA=A+A.nth(5)*E*K
    A0=T*U*AA-S*in_phys(J(p),eta)
    A1=T*U*in_phys(C,eta)+S*in_phys(J(F),eta)
    Q0,R0=divmod(A0,T*E)
    Q1,R1=divmod(A1,T*E)
    assert not R0 and not R1 and Q0.degree()<=12 and Q1.degree()<=11
    for t in [*old,*new]:
        assert S.eval(t)==J(DD(omega,t)).eval(1)
    for t in new:
        assert t*E.eval(t)*S.eval(t) and K.eval(t)>0
        ht=t*U/S.eval(t)
        y=t/eta
        row0=ht*AA.eval(t)-J(p).eval(y)
        row1=ht*C.eval(y)+J(F).eval(y)
        for Qi,vi in zip((Q0,Q1),(row0,row1)):
            assert vi*S.eval(t)==t*E.eval(t)*Qi.rem(L).eval(t)
            assert Qi.rem(L).degree()<=2
    assert any(Qi.rem(L) for Qi in (Q0,Q1))

if __name__=="__main__":
    test((Q("11/10"),Q("7/5"),Q("1/11"),Q("1/300"),Q("7/11"),
          [Q(j,17) for j in (1,2,5,6,8,13)],[Q(j,17) for j in (3,9,16)]))
    test((Q("13/12"),Q("6/5"),Q("2/9"),Q("-1/187"),Q("13/19"),
          [Q(j,23) for j in (1,4,5,9,11,19)],[Q(j,23) for j in (2,10,20)]))
    print("Exact six-label numerator factors and the two saturated degree-two tests verified on two rational specializations.")
