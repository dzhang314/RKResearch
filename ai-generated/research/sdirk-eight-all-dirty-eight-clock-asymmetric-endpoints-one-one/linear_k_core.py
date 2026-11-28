#!/usr/bin/env python3
"""Visible endpoint, arithmetic front: absorb the unseen D into quadratic K."""
from sympy import QQ,Poly,symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_poly
H,h,u=field('h,u',QQ);Z,O=H.zero,H.one
PR,t=ring('t',H);m=1+h;a=-h;b=h
C=fmpq_mpoly_ctx.get(('h','u'),ordering='lex');hh,uu=C.gens()
L3=lambda t:t**3-3*m*m*t/5
L4=lambda t:t**4-6*m*m*t*t/7+3*m**4/35
kap=lambda x:1+2*x-x*x
D0=lambda x:-2+x+4*x*x-x**3
pc=lambda x:4*x**3-12*x*x+3*x+2
q=lambda x:-kap(x)*pc(x)/D0(x)
def at(A,x):return sum((g if i==0 else g*x**i for (i,),g in A.items()),Z)
def co(A,i):return A.get((i,),Z)
def interp(xs,vals):
    X=PR.zero
    for i,(x,y) in enumerate(zip(xs,vals)):
        P=PR.one
        for j,z in enumerate(xs):
            if i!=j:P*=(t-z)/(x-z)
        X+=y*P
    return X

def fl(a):return C.from_dict({I:Q(int(z.numerator),int(z.denominator)) for I,z in a.items()})
def deg(A):return tuple(map(int,A.degrees()))
def strip(P,gs):
    assert P
    for r in gs:
        while not P.is_constant():
            a=P.gcd(r)
            if a.is_constant():break
            P,R=divmod(P,a);assert not R
    return P/P.leading_coefficient()
def hp(P):
    D=P.to_dict();assert not any(j for i,j in D)
    return fmpq_poly([D.get((i,0),0) for i in range(int(P.degrees()[0])+1)])
def cases(lr):
    if lr=='A2':return -3*h,kap(2*h)/2,q(2*h)/2,(3*2*h-2,D0(2*h))
    if lr=='A3':return Z,q(h)/2,kap(h)/2,(3*h-2,D0(h))
    return 3*h-2,kap(2*h)/2,kap(2*h)/2,(2*h-1,2*h-2)
x,y=a+u,a+2*u
g,gp=kap(u)/2,q(u)/2
F=interp((a,x,y),(2*L4(a),L4(x)/g,L4(y)/gp))
T=interp((a,x,y),(O/2,g,gp))
fa=L3(a)/L4(a)
Lc,rr=divmod(L3(t)-fa*L4(t),t-a);assert not rr

def pure(lr):
    z,ra,gz,gr=cases(lr);J=-2*L4(a)/ra
    E0=-J*at(T,b)-2*L4(b);E1=at(F,b)+J/2
    H0=-J*at(T,z)-L4(z)/gz;H1=at(F,z)+J*gz
    gg=(h,m,L4(a),ra,gz,*gr,u,3*u-2,D0(u),g,gp,x-b,y-b,x-z,y-z,z-a,z-b)
    return (E0,E1),(H0,H1),gg,(z,ra,gz,J)

def setup(lr,which=0):
    P,R,guards,(z,ra,gz,J)=pure(lr)
    L=(P,R)[which]
    lam=-L[0]/L[1]
    Gp=guards+tuple(L)+(lam*ra-O/2,)
    assert all(Gp)
    gg=tuple(fl(q.numer) for q in Gp);gh=tuple(q for q in gg if deg(q)[1]==0)
    A=lam*F-J*T
    K0=interp((x,y,b),(lam*at(Lc,x)/g,lam*at(Lc,y)/gp,2*at(Lc,b)))
    K1=interp((x,y,b),(-lam*L4(x)/g,-lam*L4(y)/gp,-2*L4(b)))
    def Trow(D3,Ar):
        return ((10-5*m/3)*co(D3,3)+(10-10*m/9)*co(D3,1)/m**2
          -35*((6-m)*co(Ar,0)+m*m*(6-5*m/3)*co(Ar,2))/(12*m**4))
    T0=Trow((t-a)*K0+fa*A,A)
    T1=Trow((t-a)*K1+(t-a)*A,PR.zero)
    C0=gz*at(K0,z)-at(Lc,z); C1=gz*at(K1,z)+L4(z)
    W=P[0]*R[1]-P[1]*R[0]
    D=T0*C1-T1*C0
    for rr in (W,D,lam,*Gp):assert strip(fl(rr.denom),gg).is_constant()
    return W,D,gg,gh,(T0,T1,C0,C1,K0,K1,A,lam)
