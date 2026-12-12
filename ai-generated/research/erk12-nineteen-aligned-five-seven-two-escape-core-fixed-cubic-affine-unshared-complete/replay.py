#!/usr/bin/env python3
"""Exact fixed-polynomial certificates closing the unshared affine chart."""
from itertools import combinations
from math import prod

import sympy as S
from flint import fmpz_mod_poly_ctx


def symbolic():
    X,p,I,J,R,h,b=S.symbols("X p I J R h b")
    e0,e1,q0,q1=S.symbols("e0 e1 q0 q1")
    P=X**3-I*X**2+J*X-R
    ell=e0+e1*X
    Q=q0+q1*X
    cal=X**2*(X-p)*ell+4*P*Q
    K=e1+4*q1
    A=-(X-p)*S.rem(X**2*(X-p),P,X)
    C=K*X**3-X*(X-p)*(4*Q+ell)
    assert S.degree(C,X)<=2 and S.degree(A,X)==3
    mis=K*h*X**3-b*A-h*C
    VA=(X-p)*(b*X*(X-p)/4+h*Q)
    assert S.expand(mis-4*X*VA-(X-p)*(h*X*ell-b*P))==0
    assert S.cancel(mis.subs(b,h*X*ell/P)-h*X*(X-p)*cal/P)==0
    assert S.expand(A+(X-p)*((I-p)*X**2-J*X+R))==0
    phi=X**2*(6*X**2-15*p*X+10*p*p)/120
    Ph=X**5/120-p*X**4/40+p*p*X**3/48
    B=S.integrate(X*A,X)/X
    assert S.expand(S.diff(X*B,X)-X*A)==0
    assert S.expand(S.diff(X*Ph,X)-X*phi)==0
    print("two original grade-six witnesses: exact mismatch identity and scalar primitives")


def fixed_gates():
    prime=787
    C=fmpz_mod_poly_ctx(prime)
    X=C([0,1])
    D5=C([-1,20,-120,300,-330,132])
    rs=sorted(int(x)for x,m in D5.roots()if m==1)
    assert D5.degree()==5 and rs==[21,253,394,535,767] and len({0,1,*rs})==7
    iv=lambda x:pow(int(x)%prime,-1,prime)

    def det3(pol):
        a,b,c=[[int(v[i])for i in range(3)]for v in pol]
        return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%prime

    def det2(a,b):
        return (a[0]*b[1]-a[1]*b[0])%prime

    receipts=[[] for _ in range(5)]
    for roots in combinations(rs,3):
        I=sum(roots)
        J=sum(a*b for a,b in combinations(roots,2))
        R=prod(roots)
        P=prod(X-z for z in roots)
        for p,q in [tuple(z for z in rs if z not in roots),
                    tuple(z for z in rs if z not in roots)[::-1]]:
            k2=3*I*p*p-4*J*p+6*R-2*p**3
            k1=-4*I*p**3+5*J*p*p-8*R*p+3*p**4
            k0=R*p*p
            M=(k0+k1*X+k2*X**2)*iv(k2)
            assert M.degree()==2 and all(M(z)!=0 for z in [0,p,q,*roots])
            D,rem=divmod(1-P*iv(P(p)),X-p)
            assert rem==0
            Lam=(6*X*X-9*p*X+p*p+p**3*D)*iv(120)
            gcd,inv,_=(X*(X-p)).xgcd(M)
            assert gcd==1
            JS=inv*P%M
            raw_gate=(X-p)*M+4*Lam*(-int(M[1])-2*X+2*p**3*iv(k2)*JS)
            assert raw_gate.degree()==3 and raw_gate.gcd(raw_gate.derivative()).degree()==0
            assert raw_gate.gcd(M*(X-p)*P).degree()==0

            A=-(X-p)*((I-p)*X**2-J*X+R)
            B1=sum((int(A[i])*X**(i+1)*iv(i+2)for i in range(4)),C([]))
            B2=-X**5*iv(120)+p*X**4*iv(40)-p*p*X**3*iv(48)
            phi=X**2*(6*X**2-15*p*X+10*p*p)*iv(120)
            lag=lambda z:prod((X-a)*iv(z-a)for a in roots if a!=z)

            def adjusted(B):
                b0=int(B(p))*iv(phi(p))
                F0=B-b0*phi
                Q=sum((int(F0(z))*iv(z*(z-p)**2)*lag(z)for z in roots),C([]))
                mu=(-int(B(q))*iv(phi(q))+b0)*iv(q-p)
                return Q,Q+mu*Lam,b0

            Q1,R1,b01=adjusted(B1)
            Q2,R2,b02=adjusted(B2)
            E=(4*X+b01)*Lam+(X-p)*Q1
            assert E.degree()==3 and raw_gate.gcd(E).degree()==0
            raw_result=int(raw_gate.resultant(E))
            different_actives=det3([Lam,Q1,Q2])
            assert R1.degree()==2 and R2.degree()==2 and R1.gcd(R2).degree()==0
            different_mixed=int(R1.resultant(R2))

            def quiet_first(B,Q,b0,d):
                U=-int(B(q))*iv(phi(q))
                return int(Q(q))+(U+b0)*iv(q-p)*int(Lam(q)), d-U

            def active_first(B,Q,b0,d):
                U=-b0-(q-p)*int(Q(q))*iv(Lam(q))
                return int(B(q))+int(phi(q))*U, d-U

            dQ=-4*int(A(q))*iv(q*(q-p)**2)
            dA=4*q
            matched_quiet=det2(quiet_first(B1,Q1,b01,dQ),quiet_first(B2,Q2,b02,0))
            matched_active=det2(active_first(B1,Q1,b01,dA),active_first(B2,Q2,b02,0))
            values=[raw_result,different_actives,different_mixed,matched_quiet,matched_active]
            assert all(v%prime!=0 for v in values)
            for row,value in zip(receipts,values):
                row.append(value)
    assert all(len(row)==20 for row in receipts)
    products=[prod(row)%prime for row in receipts]
    assert products==[119,219,397,1,382]
    print("split prime 787: 20 fixed tuples, all denominators and requested polynomial degrees verified")
    print("raw cubics resultant product 119; two-active rank product 219; active/quiet quadratic resultant product 397")
    print("same-clock quiet-first and active-first affine determinant products 1 and 382")
    print("complete unshared affine fixed-cubic chart excluded; unrestricted real ERK12 remains 19–20")


if __name__=="__main__":
    symbolic()
    fixed_gates()
