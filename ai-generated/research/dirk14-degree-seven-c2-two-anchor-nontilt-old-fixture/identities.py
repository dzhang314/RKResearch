#!/usr/bin/env python3
"""Exact moving marked branch, cofactor quotient, and first-pure rate."""
from sympy import Poly, QQ, Rational as Q, cancel, integrate, invert, rem, symbols

def verify():
    t,u=symbols("t u")
    P=t*(t**3-Q(12,7)*t*t+Q(6,7)*t-Q(4,35))
    C=t*(t-1)*(7*t-4)*(11*t*t-12*t+2)/77
    C4=cancel(C/t)
    E,T,V,R,S=(integrate(p,t)for p in (P,t*P,C,t*C,t*(t-1)*P))
    U=-(t-1)*(31*t-4)/12
    D=-2*(t-1)
    M=5*(t-1)*(55*t-52)/132
    d=cancel((4+u+3/u)/8)
    m=(u-3)**2*(u+1)*(u+3)**3*(u*u+7)/(17920*u**4*(11*u-15))
    ev=lambda p:cancel(p.subs(t,d))
    cc=ev(C);delta=m-ev(P)
    assert cancel(cc*(ev(T-E)-m*ev(U-D))+(d-1)*delta*(ev(V)+m*ev(M)))==0
    ad=cancel((ev(V)+m*ev(M))/cc)
    vi=invert(P,C4,t)
    Ir=rem(R*vi,C4,t)
    Is=rem(S*vi,C4,t)
    cr=cancel((ev(Ir)+(-ev(R)+d*cc*ad)/m)/ev(C4))
    ca=cancel(cr+(-ev(Is)+(ev(S)+d*(d-1)*delta*ad)/m)/ev(C4))
    assert cancel(cr-5*u*(11*u-35)/(6*(u*u+7)))==0
    assert cancel(ca-28*u/(3*(u*u+7)))==0
    mu=56/(5*(11*u-35))
    assert cancel(ca-mu*cr)==0
    alpha=(d-1)*delta
    de=cancel(-cc*(t-1)*P-alpha*C)
    atd=cancel((-(t-1)*P*V-C*(E-T))/de)
    atx=cancel((cc*(E-T)-alpha*V)/de)
    rho=d*cc*atd+t*C*atx-R
    action=S+rho+d*alpha*atd-t*(t-1)*P*atx
    poly=14*t*t-2*t*u-14*t+u+3
    den=35*(11*u-35)*(42*t**3-5*t*t*u-63*t*t+5*t*u+27*t-u-3)
    assert cancel(action-mu*rho+2*t**3*(t-1)**3*poly**2/den)==0
    assert cancel(poly.subs(u,(-14*t*t+14*t-3)/(1-2*t)))==0
    print("rational ninth branch and exact first-pure high-rate square")
