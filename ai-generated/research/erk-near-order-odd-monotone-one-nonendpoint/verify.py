#!/usr/bin/env python3
"""Exact replay for the odd monotone one-exception branches."""
from math import factorial
import sympy as S
Q=S.Rational

def zero(x):assert S.cancel(x)==0,x

def check_grade_and_caps():
    h=S.Symbol('h',positive=True,integer=True)
    # Asymmetric p=2h+3, tail n=h+2, pure-tail vector grade h+2.
    p=2*h+3;n=h+2;g=h+2
    assert S.expand(g+n-1-p)==0 and S.expand(2*g-1-p)==0
    assert S.expand((h+1)+h-(p-2))==0 # ordinary E(t)(t−1)^h
    assert S.expand(h-(p-4)/2)==Q(1,2) # Mδ^h→0
    zero(Q(1,2)-(h+1)/p-1/(2*p))
    # Balanced p=2h+1, q=h−1; target cap Mδ^(h−3/2).
    p=2*h+1
    assert S.expand(h-1-(p-4)/2)==Q(1,2)
    assert S.expand((h-2)+(h-1)-(p-4))==0
    assert S.expand(2*(h-2)+1-(p-4))==0
    assert S.expand((h+1)+(h-1)-(p-1))==0 # root top-mask degree
    assert S.expand((h-2)+2+2-(h+2))==0 # first isolated input grade
    print("All asymmetric Hankel/moment grade budgets and odd cap exponents: exact.")

def check_moments():
    for h in range(2,21):
        # Asymmetric tail m_h target integral, sign nonzero.
        p=2*h+3;a=Q(h+1,p)
        B=Q(factorial(h)**2,factorial(2*h+1))
        assert B*(Q(1,2)-a)==B/(2*p)!=0
        mixed=(-1)**(h+1)*Q(factorial(h+1)**2,(h+1)*factorial(p))
        assert mixed!=0
        # Balanced critical #1 at zero, #2 at one.
        p=2*h+1
        dens0=Q(factorial(h-1)*factorial(h),factorial(2*h))
        mean0=Q(factorial(h)**2,factorial(2*h+1))/dens0
        assert mean0==Q(h,p)
        dens1=Q(factorial(h)*factorial(h-1),factorial(2*h))
        mean1=Q(factorial(h+1)*factorial(h-1),factorial(2*h+1))/dens1
        assert mean1==Q(h+1,p)!=mean0
        # Effective prefix r=h+2 density exponent h−1.
        r=h+2
        I=lambda j:Q(factorial(p)*factorial(j),factorial(j+p-r+1))
        assert I(h)==p*factorial(h) and I(h+1)==factorial(h+1)
        assert (I(h+1)-mean1*I(h))/(h-1)==0
        assert (I(h+1)-mean1*I(h))/h==0
        assert I(h+1)/(h+1)==factorial(h)
    print("Beta means, nonzero asymmetric moment, and all balanced critical target values h2..20: exact.")

def check_support():
    for h in range(2,9):
        # Asymmetric pure-tail support in a full p-stage dummy tableau.
        p=2*h+3;c=S.Matrix([0,*S.symbols(f'c2:{p+1}')]);C=S.diag(*c);I=S.eye(p)
        A=S.zeros(p)
        for i in range(p):
            for j in range(i):A[i,j]=S.Symbol(f'a{i+1}_{j+1}')
        F=S.ones(p,1)
        for j in range(h):F=(C-c[j]*I)*F
        g=A*F
        assert all(S.expand(v)==0 for v in g[:h+1])
        # Balanced isolated input proof uses prefix h+2 similarly.
        r=h+2;c=c[:r];C=S.diag(*c);I=S.eye(r);A=A[:r,:r]
        beta=S.Matrix(1,r,S.symbols(f'b1:{r+1}'))
        F=S.ones(r,1)
        for j in range(h-2):F=(C-c[j]*I)*F
        u,v,a,w=c[-4:]
        G=(C-u*I)*F;J=(C-v*I)*G
        for vec in [(C-v*I)*(C-a*I)*A*F,(C-a*I)*A*G,A*J]:
            assert all(S.expand(x)==0 for x in vec[:-1])
        lu=beta[-1]*A[-1,h-2]*F[h-2]
        lv=beta[-1]*A[-1,h-1]*F[h-1]
        la=beta[-1]*A[-1,h]*F[h]
        zero(beta[-1]*(A*F)[-1]-lu-lv-la)
        zero(beta[-1]*(A*G)[-1]-(v-u)*lv-(a-u)*la)
        zero(beta[-1]*(A*J)[-1]-(a-u)*(a-v)*la)
        # Difference of root masks isolates the same bounded lower-degree moment.
        tt,ww,xx=S.symbols('tt ww xx')
        zero((tt-xx)-(tt-ww)-(ww-xx))
    print("Pure-tail support and shifted head-mask identities h2..8: exact.")

def check_rank():
    # In the limiting augmented matrix the last power row is zero except for g.
    # Expand the determinant along that row and column to obtain the exact pivot determinant.
    for h in range(1,9):
        # The leading anti-triangular Hankel block has determinant ±m_h^(h+1).
        mom=list(S.symbols(f'm0:{h+1}'))+[S.Integer(0)]*(h+2)
        H=S.Matrix(h+1,h+1,lambda i,j:mom[i+j])
        d=(-1)**(h*(h+1)//2)*mom[h]**(h+1)
        # Reverse columns to check triangular diagonal rather than expanding large determinants.
        R=H[:,::-1]
        assert R.is_upper or R.is_lower
        assert all(R[i,i]==mom[h] for i in range(h+1))
        # For h≤4 independently calculate the complete augmented determinant.
        if h<=4:
            Hfull=S.zeros(h+3);Hfull[:h+1,:h+1]=H
            hh=S.Matrix(S.symbols(f'h0:{h+2}'))
            Hfull[:-1,-1]=hh;Hfull[-1,:-1]=hh.T;Hfull[-1,-1]=S.Symbol('Q')
            zero(Hfull.det()-(-hh[-1]**2*d))
    print("Tail Hankel anti-triangular rank and augmented determinant: exact.")

if __name__=='__main__':
    check_grade_and_caps();check_moments();check_support();check_rank()
