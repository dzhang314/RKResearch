"""Actual two-old, cubic-honest common-quartic-factor mesh."""
from after3_util import *
from fractions import Fraction as F
from itertools import combinations
from flint import arb, fmpq, ctx
ctx.prec=800
o,z=arb(1),arb(0)
def Q(n=0,d=1):
    q=F(n)/d
    return arb(fmpq(q.numerator,q.denominator))
def eq(x):
    assert 0 in x and abs(x)<Q('1e-80'),x
def G(x):assert 0 not in x,x
def live(x):assert x
Z,O=F(0),F(1)
A0,u,s=F(1,3),F(2,3),F(3,2)

def literal_mesh():
    v,w,l,m=F(3,50),F(9,100),F(9,50),F(18,25)
    tt=[A0*s,v,w]
    K=[Z,O,A0*u,A0]+tt+[l,m]
    assert len(set(K))==9
    t,x=v/A0,w/A0
    assert t!=1 and x!=1
    U=lambda y:-s*t*y*y/2+(s+t)*y**3/3-y**4/4
    assert U(x)
    a,b=[ev(f,x,Z)for f in cards([Z,s,t],F,live)[1:]]
    P=nodal(K,F)
    ps=[nodal([a0 for a0 in K if a0!=b0],F)for b0 in tt]
    C=[a0*U(x)-a*b0*U(s)-b*c0*U(t)for b0,c0,a0 in zip(*ps)]
    mat=[[integ([Z]*j+p,F)for j in range(3)]for p in (P,C)]
    det=mat[0][0]*mat[1][1]-mat[0][1]*mat[1][0]
    assert det
    b0=(mat[1][2]*mat[0][1]-mat[0][2]*mat[1][1])/det
    b1=(mat[1][0]*mat[0][2]-mat[0][0]*mat[1][2])/det
    W=[b0,b1,O]
    discr=b1*b1-4*b0
    assert discr>0
    assert W==[F(226789233583663,538011375438570),F(-11197885273827,8151687506645),O]
    E=mul(P,W,Z)
    assert integ(E,F)==0 and integ(mul(C,W,Z),F)==0
    gs,gt,gx,g0=[integ(mul(nodal([a0 for a0 in K if a0!=b0],F),W,Z),F)for b0 in [*tt,Z]]
    assert gs and gt and gx and g0
    q1,q2,q0=gt/gs,gx/gs,g0/gs
    pol=linterp([Z,s,t],[Z,U(s),q1*U(t)],F,live)
    assert ev(pol,x,Z)==q2*U(x)
    assert pol[-1]
    xi=-pol[1]/pol[2]
    assert xi==F(155981155964738463,548882242520338100)
    oldf=-u/4
    f_s=oldf*s*s/2
    # LY = p+s*q = t²/2, LY² = p+s²*q = t³/3.
    # Different symbolic equivalent used below to guard this old1 tap.
    pp=(s*t*t/2-t**3/3)/(s-1)
    rr=(t*t/2-pp)/s
    assert pp+s*rr==t*t/2 and pp+s*s*rr==t**3/3
    f_t=oldf*pp
    cp=cards([Z,s,t],F,live)
    aa=ev(cp[0],xi,Z)
    assert aa
    H0=-(f_s*ev(cp[1],xi,Z)+q1*f_t*ev(cp[2],xi,Z))/aa
    assert H0 and abs(H0/q0)>F(1,2500)
    det=(s-1)*(t-1)/oldf
    H=linterp([Z,s,t],[H0,f_s,q1*f_t],F,live)
    assert ev(H,xi,Z)==0
    Gp=[a0+det*b0 for a0,b0 in zip(pol,H)]
    assert ev(Gp,xi,Z)==0 and Gp[0]==det*H0
    return dict(t=t,x=x,l=l,m=m,W=W,E=E,K=K,H=H,G=Gp,xi=xi,gs=gs,pp=pp,rr=rr,
                q=(q1,q2,q0),h0=H0,poly=pol,det=det)
