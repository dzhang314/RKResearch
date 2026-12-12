#!/usr/bin/env python3
"""Exact symbolic identities and fixed-label gates for the unshared affine inlet."""
from itertools import combinations
from math import prod

import sympy as S
from flint import fmpz_mod_poly_ctx


def coefficient_forms(I, J, R, p):
    H = -4*I*p**2+6*J*p-6*R+3*p**3
    k2 = 3*I*p**2-4*J*p+6*R-2*p**3
    k1 = -4*I*p**3+5*J*p**2-8*R*p+3*p**4
    k0 = R*p**2
    return H, k2, k1, k0


def symbolic():
    t,u,p,I,J,R,X=S.symbols("t u p I J R X")
    P=lambda x:x**3-I*x**2+J*x-R
    ell_t=-P(t)/t**2
    ell_p=P(p)*(3*p*p-4*p*(u+t)+6*u*t)/(t*p*p*(p-2*u))
    ell=lambda x:ell_t+(x-t)*(ell_p-ell_t)/(p-t)
    H,k2,k1,k0=coefficient_forms(I,J,R,p)
    F0=H*t*u+R*(p*p-2*p*(t+u))
    E0=t*(p-2*u)*u*ell(u)-P(u)*(2*t-p)
    assert S.cancel(E0+(p-u)*(t-u)*F0/(p*p*t))==0
    Q=(t*p*u+((t-p)*(p-2*u)-p*u)*X)/(4*t*(p-2*u))
    calX=X**2*(X-p)*ell(X)+4*P(X)*Q
    F2=S.cancel(p*p*t*t*(p-2*u)*calX/(t-X))
    K2=k2*X**2+k1*X+k0
    assert S.denom(F2)==1
    assert S.expand(F2-X*(p-X)**2*F0-p*t*(X-u)*K2)==0
    assert S.cancel(calX-((t-X)*X*(p-X)**2*F0)/(p*p*t*t*(p-2*u))
                    +(X-t)*(X-u)*K2/(p*t*(p-2*u)))==0
    assert S.cancel(-4*Q*(X-p/2)/X+(X-p)*(1-p/(2*t))
                    -p**2*(X-t)*(X-u)/(2*X*t*(p-2*u)))==0

    tau,xi,xj,yi,yj=S.symbols("tau xi xj yi yj")
    diff=tau*xi*yi+(1-tau)*xj*yj-(tau*xi+(1-tau)*xj)*(tau*yi+(1-tau)*yj)
    assert S.expand(diff-tau*(1-tau)*(xi-xj)*(yi-yj))==0
    print("symbolic shear product defect, affine ratio factors, middle quadratic and V read: exact")


def fixed_gates():
    prime=787
    C=fmpz_mod_poly_ctx(prime)
    X=C([0,1])
    D5=C([-1,20,-120,300,-330,132])
    rs=sorted(int(x)for x,m in D5.roots()if m==1)
    assert D5.degree()==5 and rs==[21,253,394,535,767] and len({0,1,*rs})==7
    vals=[[] for _ in range(7)]
    iv=lambda x:pow(int(x)%prime,-1,prime)
    for roots in combinations(rs,3):
        I=sum(roots)
        J=sum(a*b for a,b in combinations(roots,2))
        R=prod(roots)
        P=prod(X-a for a in roots)
        for p,q in [tuple(a for a in rs if a not in roots),
                    tuple(a for a in rs if a not in roots)[::-1]]:
            H,k2,k1,k0=coefficient_forms(I,J,R,p)
            K2=k2*X**2+k1*X+k0
            assert K2.degree()==2 and K2.gcd(K2.derivative()).degree()==0
            guards=[int(K2(z))for z in [0,p,q,*roots]]
            assert H%prime!=0 and (H-4*R)%prime!=0 and all(z!=0 for z in guards)
            M=K2*iv(k2)
            D,rem=divmod(1-P*iv(P(p)),X-p)
            assert rem==0
            L2=(6*X**2-9*p*X+p*p+p**3*D)*iv(120)
            for z in roots:
                phi=z*z*(6*z*z-15*p*z+10*p*p)*iv(120)
                assert L2(z)==C([phi*iv(z*(z-p))])[0]
            g,inv,_=(X*(X-p)).xgcd(M)
            assert g==1
            JS=(inv*P)%M
            assert JS.degree()<=1 and (JS*X*(X-p)-P)%M==0
            delta=-int(M[1])-2*X
            gate=(X-p)*M+4*L2*(delta+2*p**3*iv(k2)*JS)
            assert gate.degree()==3 and gate.gcd(gate.derivative()).degree()==0
            assert gate.gcd(M*(X-p)*P).degree()==0
            ph=q*q*(6*q*q-15*p*q+10*p*p)*iv(120)
            qi=iv(q*(q-p))
            quiet=int(M(q))*(q-p)+4*ph*qi*(int(delta(q))-4*int(M(q))*(q-p*iv(2))*qi)
            assert quiet%prime!=0
            data=[H,H-4*R,k2,k1*k1-4*k0*k2,guards[2],quiet,int(gate.leading_coefficient())]
            for bucket,value in zip(vals,data):
                bucket.append(value)
    assert all(len(bucket)==20 for bucket in vals)
    products=[prod(bucket)%prime for bucket in vals]
    assert products==[63,667,112,330,585,97,418]
    print("split prime 787: 20 fixed tuples; H, H−4R, quadratic leader, discriminant, K2(q) products 63, 667, 112, 330, 585")
    print("middle quadratic guards verified; quiet12/raw11 and fixed cubic leader products 97, 418")
    print("all 20 raw matching cubics are squarefree and avoid the old fixed factors")
    print("unshared affine inlet reduction only; the remaining moving parameter and retained11 are open")


if __name__=="__main__":
    symbolic()
    fixed_gates()
