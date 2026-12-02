#!/usr/bin/env python3
"""Independent exact contracted chronology, polar third, and zero fourth."""
from sympy import Poly,QQ,Rational as Q,cancel,fraction,integrate,interpolate,resultant,symbols

k,t,x,h=symbols("k t x h")
M=x*(x-1)*(x-k)
D=k*k-4*k+1
E=k*k-3*k+1
H0=5*k*k-14*k+5
b=k*k-k+1
hp=k**3*(2-k)/(2*k-1)
J=lambda f:Poly(f,x).integrate().as_expr()
def eq(a,b):
    assert cancel(a-b)==0
def aff(a,b):
    return cancel(a+(b-a)*(x-1)/(k-1))

def first_three():
    g=-J(M).subs(x,1)
    eq(g,-(2*k-1)/12)
    eq(J(M).subs(x,k),k**3*(2-k)/12)
    P=interpolate([(0,0),(1,1),(k,hp)],x)
    eq(J(P).subs({x:2,k:2}),Q(4,3))
    V=aff(J(P).subs(x,1),J(P).subs(x,k)/hp)
    L=aff(-J(x*M).subs(x,1),-J(x*M).subs(x,k)/hp)
    A=(4*k*k-13*k+4)*x+k*(k+1)
    Z=3*x*x-5*(k+1)*x+10*k
    eq(L-x*g,A/(60*(k-2)))
    eq(J(x*M)-x*J(M),-x**3*Z/60)
    e=(h-P)/M
    raw=cancel(J(P)+e*J(M)-h*(V-e*g))
    hs=x**3*(k-2)*Z/A
    eq(raw.subs(h,hs),-3*x**3*(x-k)*(x-1)*(D*x+k*(k+1))**2/((2*k-1)*A**2))
    eq(resultant(A,Z,x),18*k*(2*k-5)*(5*k-2)*E)
    eq(A.subs(k,Q(2,5)),Q(-14,25)*(x-1))
    eq(A.subs(k,Q(5,2)),Q(-7,2)*(x-Q(5,2)))
    # Both true real embeddings of E have the same undivided polar square.
    q0=(3-2*k)*(h-5*(k-1))**2/60
    num,den=fraction(cancel(raw.subs(x,k+1)-q0))
    mod=Poly(E,k,domain=QQ.frac_field("h"))
    assert Poly(num,k,domain=QQ.frac_field("h")).rem(mod).is_zero
    assert Poly(den,k,domain=QQ.frac_field("h")).gcd(mod).degree()==0
    assert Poly(4*k*k-13*k+4+k,k).rem(Poly(E,k)).is_zero
    z=-k*(k+1)/D
    hz=-k**3*(1+k)**2*(2-k)*H0/D**4
    eq(hs.subs(x,z),hz)
    assert Poly((-k*(k+1)-(k+1)*D),k).rem(Poly(E,k)).is_zero
    assert Poly(hz.as_numer_denom()[0]-5*(k-1)*hz.as_numer_denom()[1],k).rem(Poly(E,k)).is_zero
    p0=P-P.subs(x,z)*M/M.subs(x,z)
    eq(J(x*p0).subs(x,z),-k**5*(k+1)**4*(13*k*k-34*k+13)/(60*(k-1)**2*(2*k-1)*D**4))
    eq(5*(13*k*k-34*k+13)-13*H0,12*k)
    print("Undivided first/second/third chronology; polar common-root and true marked-square audit; no zero third.")
    return z,hz

def zero_fourth(z,hz):
    M4=x*(x-1)*(x-k)*(x-z)
    P=interpolate([(0,0),(1,1),(k,hp),(z,hz)],x)
    P=Poly(P,x).as_expr()
    p=P-P.subs(x,t)*M4/M4.subs(x,t)
    def num(f,j):
        a,b=fraction(cancel(J(f).subs(x,t)))
        q=Poly(a,t,k).exquo(Poly(t**j,t,k)).as_expr()
        return -q
    A=num(p,3);B=num(x*p,4);C=num(M4*(x-t),3)
    assert Poly(A,t).degree()==4 and Poly(B,t).degree()==4 and Poly(C,t).degree()==3
    eq(resultant(A,B,t),5*k**10*(k-2)**2*(k+1)**4*(2*k-1)**2*E**2*b**2*H0**2)
    assert Poly(C+2*k*(t-k-1)**3,k,domain=QQ.frac_field("t")).rem(
        Poly(E,k,domain=QQ.frac_field("t"))).is_zero
    print("Zero-fourth quartic pair resultant and true scalar primitive at both surviving Q(sqrt(5)) embeddings.")

if __name__=="__main__":
    zero_fourth(*first_three())
