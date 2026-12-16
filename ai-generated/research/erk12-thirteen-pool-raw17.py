#!/usr/bin/env python3
"""Exact ERK12 thirteen-effective-h test with raw physical 17.

True supported densities are shared by the both-live, both-raw and
mixed 11/12 placements. No tableaus are fitted.
"""
import sympy as s

a,y,z,p,q,u,T,F,R=s.symbols("a y z p q u T F R")


def primitive(f,*gens):
    poly=s.Poly(f,*gens,domain=s.QQ).clear_denoms()[1].primitive()[1]
    assert poly
    return -poly if poly.LC()<0 else poly


def D5(x):
    return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1


def L6(x):
    return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1


# These five densities are all supported through physical 10.
L=y*(y-a)**2/4
def J(f):
    return s.cancel(s.integrate(y*f,y)/y)
M=J(L)
Q0=s.cancel(M/y)
Xpair=y*y-q*y+p
Bpair=y*y-u*y+T
base=[M,y*M,J(y*L),Xpair*L]
A=s.Matrix([[s.Poly(row,y).nth(i) for i in range(1,6)]
            for row in base+[Bpair*L]])
assert s.cancel(A.det()+a**6*(T*(a-q)+p*(u-a))/5529600)==0

# The shared second density, after the first determinant's relation.
D=s.cancel((T/(2*p)*Xpair*(y-a)**2
             +60*(a*a-a*u+T)/a**2*(y-a)*Q0).subs(u,a+T*(q-a)/p))
def weighted(poly,i):
    return sum(c/(s.Integer(k[0]+i+2)*(k[0]+i+3))
               for k,c in s.Poly(poly,y).terms())
A=s.Matrix([[weighted(row,i) for i in range(5)] for row in base+[D]])
J2=(1980*a**5*p**2-3300*a**4*p**2+10*a**4+1800*a**3*p**2
     -20*a**3*p-19*a**3*q-360*a**2*p**2+20*a**2*p*q+22*a**2*p
     +9*a**2*q**2-21*a*p*q+12*p**2)
scale=s.cancel(A.det()*p/(a**4*T*J2))
assert scale.is_Rational and scale!=0

# Same Jacobi interpolation as the earlier raw17 replay.
assert s.Poly(D5(y),y).gcd(s.Poly(L6(y),y)).degree()==0
t=a/2
N=(a-t)*D5(a)*D5(t)*L6(y)-(L6(t)*D5(a)*(a-y)+L6(a)*D5(t)*(y-t))*D5(y)
K=primitive(s.cancel(N/(a*(y-a)*(y-t))),y,a)
assert (K.degree(y),K.degree(a))==(4,8)
K0,K0rem=s.div(s.Poly(D5(y),y),s.Poly(y-t,y))
assert s.expand(K0rem.as_expr()-D5(t))==0
G=primitive(s.Poly(K.as_expr(),y).LC(),a).monic()
assert G.degree()==8


def reciprocal(K4):
    k=[s.Poly(K4,y).nth(i) for i in range(5)]
    C=s.Poly(sum(k[i]*a**i*(1+z)**(4-i) for i in range(5)),z)
    return k,[C.nth(i) for i in range(5)]


def both_live():
    k,C=reciprocal(K.as_expr())
    E=primitive(C[4]*C[1]**2-C[3]**2*C[0],a).exquo(s.Poly(a**3*(a-1)**3,a))
    assert E.degree()==24 and E.gcd(s.Poly(a*k[4]*C[3],a)).degree()==0
    d=s.cancel((1-C[1]/C[3])/a)
    ps=s.cancel((-k[1]/k[4]-2*d*k[0]/k[4])/a)
    pt=k[0]/k[4]
    A=s.cancel(J2.subs(q,a+d*p)).as_numer_denom()[0]
    B=s.cancel(p*p-ps*p+pt).as_numer_denom()[0]
    norm=primitive(s.resultant(A,B,p),a)
    assert norm.degree()==80 and norm.gcd(E).degree()==0
    _,C=reciprocal(K0.as_expr())
    E0=primitive(C[4]*C[1]**2-C[3]**2*C[0],a)
    assert E0.degree()==12 and E0.gcd(s.Poly(D5(t),a)).monic()==s.Poly(a-1,a).monic()
    print("both living: affine (24,80) gcd one; zero Legendre only forbidden a=1",flush=True)


def both_raw():
    P=2*a*a*T/(7*a*a-3*T)
    Q=s.cancel((15*a*a+12*P)/(14*a))
    J0=s.cancel(J2.subs({p:P,q:Q})).as_numer_denom()[0]
    U=(5*a*a+3*T)/(4*a)
    for K4,degrees in ((K.as_expr(),(52,55)),(K0.as_expr(),(41,39))):
        rem=s.Poly(s.prem(K4,4*a*(y*y-U*y+T),y),y)
        rows=[primitive(rem.nth(i),T,a).as_expr() for i in range(2)]
        rs=[primitive(s.resultant(f,J0,T),a) for f in rows]
        assert tuple(r.degree() for r in rs)==degrees
        assert rs[0].gcd(rs[1]).monic()==s.Poly(a**18,a).monic()
        print("both raw:",degrees,"gcd a^18",flush=True)


def mixed():
    J0=primitive(s.cancel(J2.subs({p:a*a*F*R,q:a*(F+R)})/a**4),R,F,a)
    assert J0.degree(R)==2
    Q=6*R**2-15*R+10
    A=(F-1)*Q+(2*R-1)
    B=-(F-1)*Q-(F+R)*(2*R-1)
    C=F*R*(2*R-1)

    def strip(f):
        out=primitive(f,F,a)
        for factor in (a,F,F-1,2*F-1,a-1):
            f0=s.Poly(factor,F,a)
            while not out.rem(f0):
                out=out.exquo(f0)
        return out.primitive()[1]

    for K4,first,second,expected in [
        (K0.as_expr(),((14,24),(16,26)),(152,168),s.Poly(a**16,a)),
        (K.as_expr(),((14,40),(16,42)),(304,316),s.Poly(a**16,a)*G**6),
    ]:
        U,KF=s.div(s.Poly(K4.subs(y,a*y),y),s.Poly(y-F,y))
        k,l,m,n=U.all_coeffs()
        rem=(k*(B*B-A*C)-l*A*B+m*A*A,k*B*C-l*A*C+n*A*A)
        out=[strip(s.resultant(J0.as_expr(),primitive(f,R,F,a).as_expr(),R))
             for f in rem]
        assert tuple((f.degree(F),f.degree(a)) for f in out)==first
        rs=[primitive(s.resultant(strip(KF.as_expr()).as_expr(),f.as_expr(),F),a)
            for f in out]
        assert tuple(f.degree() for f in rs)==second
        assert rs[0].gcd(rs[1]).monic()==expected.monic()
        print("mixed:",second,"exact guarded gcd",flush=True)


both_live()
both_raw()
mixed()
