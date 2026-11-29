#!/usr/bin/env python3
"""An exact independent family with three distinct ghosts before a live anchor."""
from fractions import Fraction as F
from replay import sp,X,intervals
from extension import I,idot,icard

u,r=sp.symbols("u r")
d=sp.Rational(-1,4)
rho=-r*(r+1)/(r*r-4*r+1)
v,w=r*u,rho*u
c=[u,v,w]
k2=-(2*r-1)/(r**3*(r-2))
k3=(r*r-4*r+1)**4/(r**3*(r-2)*(r+1)**2*(5*r*r-14*r+5))
kk=[sp.S.One,k2,k3]
H=[sp.cancel(1/k) for k in kk]
sumq=lambda z:sp.cancel(sum(z))
Iq=lambda p:sumq(a/(m+1) for (m,),a in sp.Poly(p,X).terms())
def card(ns,j):
    x=ns[j]
    return sp.Poly(sp.prod((X-z)/(x-z) for i,z in enumerate(ns) if i!=j),X)
def taps(ns,read):
    return [sumq(a*read[m+1]/ns[j] for (m,),a in card(ns,j).terms())
            for j in range(len(ns))]
def read(row,ns,k):
    return sumq(a*z**k for a,z in zip(row,ns))

beta=u**3/(6*d*(u-d))
M=[None]+[None]*5
aa=[]
L4=[];L5=[];R=[]
for i,(z,k) in enumerate(zip(c,kk),1):
    m={j:sp.cancel(k*z**(j+1)/(j+1)-beta*d**j) for j in range(1,6)}
    if i==3:m[3]+=L4[0]
    a=taps(c[:i],m)
    rr=lambda j:sp.cancel(read(a,c,j)+beta*d**j-k*z**(j+1)/(j+1))
    assert rr(1)==rr(2)==0
    L4.append(rr(3));L5.append(rr(4))
    R.append(sumq(x*y for x,y in zip(a,H)))
    aa.append(a)
assert L4[0]==L4[1]==L4[2]
def aff(y,z):return y[0]+(z-u)*(y[1]-y[0])/(v-u)
assert sp.cancel(L5[2]-aff(L5,w))==0
assert sp.cancel(R[2]-aff(R,w))==0
# Avoid any extra unearned condition: three values of E6/h
# and A(ch)/h automatically interpolate at quadratic degree.

nodes=[sp.S.Zero,*c,sp.S.One]
Wt=[Iq(card(nodes,j).as_expr()) for j in range(5)]
assert all(read(Wt,nodes,j)==sp.Rational(1,j+1) for j in range(5))
P=(20*r**4*u**4-20*r**4*u**3+10*r**4*u**2
   +20*r**3*u**4-40*r**3*u**3+18*r**3*u**2-16*r**3*u+r**3
   -20*r**2*u**3+18*r**2*u**2+16*r**2*u+10*r*u**2-16*r*u+1)
Ah=sumq(a*h for a,h in zip(Wt[1:4],H))
den=20*u**3*(2*r-1)*(u-1)*(r*u-1)*(r*r*u+r*r+r*u-4*r+1)
assert sp.cancel(Ah+P/den)==0
P0=10*u**4+10*u**3+17*u**2-112*u-7
assert sp.expand(8*P.subs(r,sp.Rational(-1,2))+P0)==0
assert [sp.cancel(x.subs(r,sp.Rational(-1,2))) for x in H]==[1,sp.Rational(5,32),sp.Rational(265,28561)]
assert sp.cancel(rho.subs(r,sp.Rational(-1,2))-sp.Rational(1,13))==0

def boxeval(p,a,b):
    return sum(I(F(t))*a**i*b**j for (i,j),t in sp.Poly(p,u,r).terms())
def ratbox(p,a,b):
    A,B=sp.cancel(p).as_numer_denom()
    return boxeval(A,a,b)/boxeval(B,a,b)

# A full signed ratio interval, not just an isolated special case.
Us=I(F(17637,10000),F(17640,10000))
Rs=I(F(-500001,10**6),F(-499999,10**6))
assert boxeval(P,I(Us.lo),Rs).sign()*boxeval(P,I(Us.hi),Rs).sign()==-1
assert boxeval(sp.diff(P,u),Us,Rs).sign()
ui,vi,wi=Us,Us*Rs,ratbox(rho,Us,Rs)*Us
ci=[I(0),I(F(-1,4)),ui,vi,wi,I(1)]
assert all((x-y).sign() for i,x in enumerate(ci) for y in ci[:i])
assert boxeval(den,Us,Rs).sign()
assert ratbox(k2,Us,Rs).sign() and ratbox(k3,Us,Rs).sign()
a=I(F(42,100),F(43,100))
assert all((x*a).hi<l or h<(x*a).lo
           for x in ci[1:-1] for l,h in intervals)
assert all((x*a-1).sign() for x in ci[1:-1])
wc=[I(0),ui,vi,wi,I(1)]
Wc=[sum(a/(j+1) for j,a in enumerate(icard(wc,i))) for i in range(5)]
Hi=[I(1),ratbox(H[1],Us,Rs),ratbox(H[2],Us,Rs)]
capt= Wc[-1]
live6=idot(Wc,[x**5 for x in wc])-F(1,6)
liveAch=idot(Wc[1:4],[x*h for x,h in zip(wc[1:4],Hi)])
assert capt.inside(F(33,100),F(36,100))
assert live6.inside(F(-12,100),F(-8,100))
assert liveAch.inside(F(-4,100),F(-2,100))

# Physical prefix formula. All missing entries, including every future
# stage tap and each dirty/anchor source not shown, are exactly zero.
A=[[sp.S.Zero],[d/2,d/2]]
for i,(z,hs,tap) in enumerate(zip(c,H,aa),2):
    row=[sp.S.Zero,sp.cancel(beta*hs)]+[sp.cancel(x*hs) for x in tap]
    row[0]=sp.cancel(z-sum(row));A.append(row)
A.append([Wt[0],0,*Wt[1:]])
assert [len(x) for x in A]==list(range(1,7))
assert all(sp.cancel(read(a0,[0,d,*c,1],0)-z)==0 for a0,z in zip(A,[0,d,*c,1]))
print("Independent real six-row prefix: three ghosts occur before the live weighted anchor.")
print("A guarded free interval of v/u around -1/2, with a unique real u near 1.7638.")
print("Anchor self in (0.33,0.36), E6 in (-0.12,-0.08), A(ch) in (-0.04,-0.02).")
