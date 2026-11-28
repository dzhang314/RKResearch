#!/usr/bin/env python3
"""D/S (1,1), rear sees front endpoint D, front star (actual folded product)."""
from sympy import QQ,Poly,symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_poly
from itertools import combinations
H,h,d,U=field('h,d,U',QQ);Z,O=H.zero,H.one
PR,t=ring('t',H);m=1+h;a=-h;b=h
C=fmpq_mpoly_ctx.get(('h','d','U'),ordering='lex');hh,dd,uu=C.gens()
L3=lambda t:t**3-3*m*m*t/5
L4=lambda t:t**4-6*m*m*t*t/7+3*m**4/35
kap=lambda x:1+2*x-x*x
D0=lambda x:-2+x+4*x*x-x**3
pc=lambda x:4*x**3-12*x*x+3*x+2
q=lambda x:-kap(x)*pc(x)/D0(x)
def at(A,x):return sum((g if i==0 else g*x**i for (i,),g in A.items()),Z)
def co(A,i):return A.get((i,),Z)
def fl(a):return C.from_dict({ij:Q(int(z.numerator),int(z.denominator)) for ij,z in a.items()})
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
    D=P.to_dict();assert not any(j or k for i,j,k in D)
    return fmpq_poly([D.get((i,0,0),0) for i in range(int(P.degrees()[0])+1)])
def cases(lr):
    if lr=='A2':return -3*h,kap(2*h)/2,q(2*h)/2,(3*2*h-2,D0(2*h))
    if lr=='A3':return Z,q(h)/2,kap(h)/2,(3*h-2,D0(h))
    return 3*h-2,kap(2*h)/2,kap(2*h)/2,(2*h-1,2*h-2)
P=(t-a)**2-2*(t-a)+U;chi=1+U
FF=(2*L4(t)).rem(P)
FH=FF+(2*chi*L4(a)-at(FF,a))/U*P
T=(1+2*(t-a)-(t-a)**2)/2
fA,fD=L3(a)/L4(a),L3(d)/L4(d)
f1=(fD-fA)/(d-a);f0=fA-f1*a;f=f0+f1*t
D=(t-a)*(t-d)
N,rr=divmod(L3(t)-f*L4(t),D);assert not rr
M=2*N.rem(P)

def setup(lr):
    y,ra,gy,gr=cases(lr);J=-2*L4(a)/ra
    N0,N1=co(M,0),co(M,1)
    # lambda = La * chi / Mb, exact only at the genuine endpoint b.
    Mb=at(M,b);La=2*at(N,b)
    A=La*FH-J*Mb*T
    Mbar=La*M
    D3=f*A+D*Mbar
    Z0=La*gy*at(M,y)-at(N,y)*Mb
    Z1=at(A,b)-2*L4(b)*Mb+J*La*chi/2
    Z2=at(A,y)-L4(y)*Mb/gy+J*La*chi*gy
    Z3=(10-5*m/3)*co(D3,3)+(10-10*m/9)*co(D3,1)/m**2-35*((6-m)*co(A,0)+m*m*(6-5*m/3)*co(A,2))/(12*m**4)
    # Pure U rows are independent of d. When rear D is second/star, U(b)
    # has zero intercept in lambda, and the entire nonzero lambda cancels.
    b0=-J*at(T,b)-2*L4(b);b1=at(FH,b)+J*chi/2
    c0=-J*at(T,y)-L4(y)/gy;c1=at(FH,y)+J*chi*gy
    W=b1 if not b0 else b0*c1-c0*b1
    gu=(h,m,L4(a),L4(d),d-a,d-b,d-y,y-a,y-b,ra,gy,*gr,U,U-1,chi,at(P,d),at(P,b),at(P,y),
        N0*N0-co(P,1)*N0*N1+co(P,0)*N1*N1,La,at(N,y),Mb,La*chi*ra-Mb/2)
    guards=tuple(fl(g.numer) for g in gu);assert all(guards)
    for E in (Z0,Z1,Z2,Z3,W):assert strip(fl(E.denom),guards).is_constant()
    req=[strip(fl(E.numer),guards) for E in (Z0,Z1,Z2,Z3,W)]
    assert all(deg(E)[2]<=1 for E in req)
    # Third coordinate U is affine; use minors and keep independent lower rows.
    pro=[]
    gs=[g for g in guards if deg(g)[2]==0]
    for E in req:
        if deg(E)[2]==0: pro.append(E)
    for E,F in combinations(req,2):
        if not max(deg(E)[2],deg(F)[2]):continue
        R=E.resultant(F,'U')
        if R:
            R=strip(R,gs)
            if R not in pro:pro.append(R)
    return req,pro,guards,gs
