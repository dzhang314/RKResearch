#!/usr/bin/env python3
"""Complementary T=1 mask, two non-old first rows, and non-old tau."""


from pathlib import Path
from runpy import run_path
from math import comb
assert __debug__
ap=run_path(str(Path(__file__).resolve().parent/"sdirk16-nonsparse-affine-old-pair.py"))
p=ap["p"]
Ball,one,zero,sep,margin,peval,hull,RT,M,mu,add,mul,scale,cover=(p[k]for k in
  ("Ball","one","zero","sep","margin","peval","hull","RT","M","mu","add","mul","scale","cover"))
xm,xmul,syl,detpoly,quo=(ap[k]for k in ("xm","xmul","sylvester","polynomial_det","quotient"))
def sub(a,b):return add(a,scale(b,-1))
def xap(*F):
    return [add(*(P[i]for P in F if len(P)>i))for i in range(max(map(len,F)))]
def xsc(F,b):return [mul(v,b)for v in F]
def xneg(F):return [scale(v,-1)for v in F]
def xmu(F):
    J=[[zero]]+[scale(v,one/(i+1))for i,v in enumerate(F)]
    J[0]=add(*(scale(v,(-1)**(i+1))for i,v in enumerate(J)if i))
    # J(v) = primitive minus its value at v=-1
    return xap(J,xneg(F))
mom=ap["moments"]
mm=[sum(mom[k]*comb(n,k)*(-1)**(n-k) for k in range(n+1))for n in range(7)]
def mv(F,j=0):return add(*(scale(v,mm[i+j])for i,v in enumerate(F)))
def reduced():
    r=[zero,one];s=[-one,one/2]
    Q2=[[-3*one,one],[-2*one],[one]]
    d0,d1,d2=[mv(xmu([[zero]]*i+Q2),1)for i in range(3)]
    C=[scale(s,4),add(scale(s,-1),[-2*one])]
    t=[add(scale(s,4),[2*one]),scale(s,-6),s]
    A=[mv(Q2,i)for i in range(5)]
    aj=lambda i:xap(xsc(C,A[i]),xsc(t,A[i+1]))
    b=[[A[i+2],scale(A[i+1],-1)]for i in range(3)]
    u=xap(b[1],[[zero]]+xsc(b[0],[-3*one/2]))
    v=xap(b[2],[[zero]]+xsc(b[1],[-3*one/2]))
    D=[d2,scale(d1,-1)]
    om=xap(xmul(b[1],b[1]),xneg(xmul(b[0],b[2])))
    E=xap(xsc(C,d0),xsc(t,d1))
    def wedge(i,j):
        e0=sub(mul(A[i],A[j+2]),mul(A[j],A[i+2]))
        e1=sub(mul(A[j],A[i+1]),mul(A[i],A[j+1]))
        f0=sub(mul(A[i+1],A[j+2]),mul(A[j+1],A[i+2]))
        return xap(xmul(C,[e0,e1]),xsc(t,f0))
    A1uA0v=xap(xmul(aj(1),b[1]),xneg(xmul(aj(0),b[2])),
               [[zero]]+xsc(wedge(0,1),[3*one/2]))
    L=xap(xmul(E,om),xneg(xmul(D,A1uA0v)))
    Theta=xap(wedge(1,2),[[zero]]+xsc(wedge(2,0),[3*one/2]),
               [[zero],[zero]]+xsc(wedge(0,1),[9*one/4]))
    L3=xap(xsc(L,[3*one/2]),xneg(xsc(Theta,d1)))
    assert all(v.contains0()for v in L3[-1])
    return Q2,C,t,Theta,L3[:4],A,D,E
def at(P,r):return [peval(c,r)for c in P]
def terminal(r,Y,Q2,C,t,A):
    q2=at(Q2,r)
    Z=3*Y/2
    y=Y+1;z=Z+1
    s=sep((r-2)/2)
    h=3*s;g=one/h
    CY=sep(peval(at(C,r),Y))
    CZ=peval(at(C,r),Z)
    tt=peval(at(t,r),Y)
    assert not peval(q2,Y).contains0() and not peval(q2,Z).contains0()
    b=[peval(A[i+2],r)-Y*peval(A[i+1],r) for i in range(3)]
    a=[CY*peval(A[i],r)+tt*peval(A[i+1],r)for i in range(2)]
    theta=(b[2]-Z*b[1])/sep(b[1]-Z*b[0])
    n=b[1]-theta*b[0]
    H2=-(a[1]-theta*a[0])/(CY*sep(n))
    H1=tt/CY-Y*H2
    assert not (theta-Y).contains0() and not (theta-Z).contains0() and not theta.contains0()
    assert not peval(q2,theta).contains0()
    R=RT(one);r0,r1,r2,r3,r4=R;Rsum=sum(R)
    F=[r0+r*(r3+5*r4+Rsum),r1-(r+4)*r3-(4*r+20)*r4-4*Rsum,r2+5*r3+(21-r)*r4+Rsum]
    U=[-(r1+r2-r3-9*r4-3*Rsum)/2,-(r2+5*r3+19*r4+Rsum)/2]
    bt=(CY*peval(U,y)-peval(F,y))/s
    a_z=1+(z-y-2)*CZ/h
    Kv=one/2+Z-Z*Z/2
    Vz=Kv-(1+H1*Z+H2*Z*Z)/2
    return (peval(F,z)/s+bt*a_z)*Vz-Z*peval(q2,Z)*(peval(U,z)/s+bt*g*(z-y-2))

def formal_guards():
    import sympy as S
    X,Y,r=S.symbols("X Y r")
    v=X-1
    ss=(r-2)/2
    K=-X*X/2+2*X-1
    HC=(5-X)*ss-2*(X-1)
    q2=X*X-4*X+r
    Q=v*q2
    J=lambda R:S.integrate(R,X)
    assert S.expand(3*ss*(J(K)-K)+HC*K-Q)==0
    t=ss*Y*Y-6*ss*Y+4*ss+2
    assert S.expand((-2*q2-(X-3)*HC).subs(X,Y+1)-t)==0
    FJ=(3*(r+2)*X*X-4*(r+2)*X+2*r)/24
    UJ=-(3*X-1)/12
    assert S.expand(K*FJ-ss*J(X*K)-Q*UJ)==0
    assert S.expand(HC*UJ-FJ+ss*X-ss/4)==0

    d=ss+2
    inv=r**3+9*r*r-72*r+84
    assert S.cancel(d**2*q2.subs(X,1+4*ss/d)-inv/4)==0
    assert S.Poly(S.gcd(inv,S.diff(inv,r)*d),r).degree()==0

    # Unweighted leading-in-Y identity over an arbitrary shifted moment sequence.
    A=S.symbols("A0:5")
    d0,d1,d2=S.symbols("d0 d1 d2")
    cy=4*ss-(ss+2)*Y
    c=S.Rational(3,2); z=c*Y
    a=[cy*A[i]+t*A[i+1]for i in range(3)]
    b=[A[i+2]-Y*A[i+1]for i in range(3)]
    u=b[1]-z*b[0];w=b[2]-z*b[1]
    E=d0*cy+d1*t;D=d2-Y*d1
    theta=w*(a[1]-z*a[0])-u*(a[2]-z*a[1])
    lin=E*(b[1]**2-b[0]*b[2])-D*(a[1]*u-a[0]*w)
    assert S.Poly(theta,Y).degree()<=4 and S.Poly(c*lin-d1*theta,Y).degree()<=3

def zero_tap():
    r=[zero,one];s=[-one,one/2]
    Q2=[[-3*one,one],[-2*one],[one]]
    Q=[[zero]]+Q2
    d0,d1,d2=[mv(xmu([[zero]]*i+Q2),1)for i in range(3)]
    R=RT(one);r0,r1,r2,r3,r4=R
    U0=-(r1+r2-r3-9*r4-3*sum(R))/2
    U1=-(r2+5*r3+19*r4+sum(R))/2
    b2=sep(-U1+2*r4)
    b1=3*U1-U0+2*r3+12*r4
    # The b_i here are coefficients of B_R in the shifted coordinate.
    bsum=add(s,[2*one])
    g0=scale(s,6*b2+b1)
    g1=scale(bsum,-b2)
    g2=add(scale(s,4*b2),scale(bsum,b1))
    D=sub(mul(d1,g2),mul(d2,g1))
    n1=sub(mul(d2,g0),mul(d0,g2))
    n2=sub(mul(d0,g1),mul(d1,g0))
    H=[D,n1,n2]
    m=[mv(xmul(Q2,H),i)for i in range(3)]
    variance=sub(mul(m[0],m[2]),mul(m[1],m[1]))
    F=[sub(scale(mul(s,n1),4),mul(add(scale(s,4),[2*one]),D)),
       add(scale(mul(s,n2),4),scale(mul(bsum,n1),-1),scale(mul(s,D),6)),
       sub(scale(mul(bsum,n2),-1),mul(s,D))]
    cut=mv(xmul(xmul(Q,[scale(m[1],-1),m[0]]),F))
    ex=cover(D,125)
    rr=cover(variance,125)
    assert len(D)==3 and len(variance)==7 and len(ex)==2 and len(rr)==6
    assert min(max(margin(peval(n1,x)),margin(peval(n2,x)))for x in ex)>64*Ball.unit
    assert min(margin(peval(cut,x))for x in rr)>1024*Ball.unit
    print("Zero second tap: six scalar cuts and two singular consistency cuts.")

def linked():
    Q2,C,t,TH,L,A,D,E=reduced()
    Res=detpoly(syl(TH,L))
    assert len(Res)==26
    invalid=[84*one,-72*one,9*one,one]
    usable=quo(Res,invalid)
    assert len(usable)==23
    bad=cover(invalid,125)
    assert len(bad)==3
    for r in bad:
        sep(peval(usable,r))
        sep(peval([-72*one,18*one,3*one],r))
    rr=cover(usable,125)
    assert len(rr)==20
    final=[]
    rank=[]
    for r in rr:
        assert r.hi<4*Ball.unit
        k1,k2=at(TH,r),at(L,r)
        if margin(k1[-1]):P0,P1=k1,k2
        else:P0,P1=k2,k1
        for Y in cover(P0,108):
            if not peval(P1,Y).contains0():continue
            Z=3*Y/2
            cy=peval(at(C,r),Y);tt=peval(at(t,r),Y)
            a0,a1,a2=(cy*peval(A[i],r)+tt*peval(A[i+1],r)for i in range(3))
            b0,b1,b2=(peval(A[i+2],r)-Y*peval(A[i+1],r)for i in range(3))
            dd=peval(at(D,r),Y);ee=peval(at(E,r),Y)
            value=dd*(a1*a1-a0*a2)+ee*((a2-Z*a1)*b0-(a1-Z*a0)*b1)
            if margin(value):
                rank.append(value)
            else:
                final.append(terminal(r,Y,Q2,C,t,A))
    assert len(rank)==4 and len(final)==16
    assert min(map(margin,rank))>64*Ball.unit
    assert min(map(margin,final))>128*Ball.unit
    print("Linked second clock: four rank cuts and sixteen paid terminal-row cuts.")

def affine_zero_gamma():
    vals=[RT(Ball.fromval(T))[4]for old in ((1,2,3),(1,3,5))for T in old]
    assert min(map(margin,vals))>Ball.unit
    print("Affine zero primitive scale, two non-old initial clocks: six terminal degree cuts.")

if __name__=="__main__":
    formal_guards()
    zero_tap()
    linked()
    affine_zero_gamma()
