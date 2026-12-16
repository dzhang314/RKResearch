#!/usr/bin/env python3
"""Pilot uniform y-projection nonidentity in the regular fresh-terminal chart."""
assert __debug__
from pathlib import Path
from runpy import run_path
provider=Path(__file__).resolve().with_name("sdirk16-affine-linked-terminal-one-old-a-exclusion.py")
u,_,Ball,link=run_path(str(provider))["setup"](3584)
one,zero,sep,margin,peval,hull,M,mu,add,mul,sub,scale,quo,cover,tighten=(
 u[k]for k in("one","zero","sep","margin","peval","hull","M","mu","add","mul","sub","scale","quo","cover","tighten"))
def syl(A,B):
 n,m=len(A)-1,len(B)-1
 return link["numeric_det"]([[zero]*i+P[::-1]+[zero]*(k-i-1)
                             for P,k in ((A,m),(B,n))for i in range(k)])
def itp(n,fn,grid=None):
 t,h=(-127*one/64,one/4) if grid is None else grid
 D=[fn(t+j*h)for j in range(n+1)]
 out=[zero];F=[one]
 for j in range(n+1):
    out=add(out,scale(F,D[0]))
    if j<n:
      D=[(b-a)/(j+1)for a,b in zip(D,D[1:])]
      F=mul(F,[-(t+j*h)/h,one/h])
 return out

def rows_fixed(a):
 b=2*a-one
 old=[one,a,b];Q=hull(old)
 K,C=u["ap"]["old_data"](a)
 f=mu(K);gamma=sep(K[2]*(C[1]+one/3))
 q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
 bb=[q2,-q1];l=[-q1,q0];cc=[q3,-q2]
 OM=add(mul(bb,bb),mul(l,cc))
 seed=[]
 for i,xx in enumerate(old):
    P=hull(old[:i]+old[i+1:])
    seed.append(scale(P,one/sep(peval(K,xx)*peval(P,xx))))
 def model(R):
    F=add(*(scale(P,peval(R,x))for P,x in zip(seed,old)))
    U=scale(quo(sub(mul(K,F),R),Q),one/gamma)
    return sub(mul(C,U),F),U
 B,U=model([zero,zero]+[v/(i+2)for i,v in enumerate(K)])
 BX=add(B,[zero,one])
 BR,UR=map(list,zip(*(model(u[i])for i in ("R0","R1","R2"))))
 BR,UR=list(map(list,zip(*BR))),list(map(list,zip(*UR)))
 def mh(P,xv):
    return add(*(scale(Q,xv**i)for i,Q in enumerate(P)))
 def once(y,j):
    b_y=add(bb,scale(l,y))
    z_n=sub(cc,scale(bb,y))
    sh=add(scale(b_y,y),z_n)
    nh=sub(z_n,scale(b_y,y+2))
    B2=mul(b_y,b_y);Z2=mul(z_n,z_n);BZ=mul(b_y,z_n)
    fy=peval(f,y);cy=peval(C,y)
    N=add(scale(add(scale(B2,K[0]),scale(BZ,K[1]),scale(Z2,K[2])),cy),scale(OM,fy))
    W=sub(scale(add(scale(B2,f[1]+y*f[2]+y*y*f[3]),
                    scale(BZ,f[2]+y*f[3]),scale(Z2,f[3])),cy),
          scale(add(scale(mul(l,b_y),cy),scale(OM,C[1])),fy))
    LX=add(scale(b_y,BX[1]),scale(sh,BX[2]))
    HX=add(scale(b_y,y+U[0]),scale(z_n,U[1]),scale(nh,peval(BX,y)))
    LR=add(mul(BR[1],b_y),mul(BR[2],sh))
    HR=add(mul(UR[0],b_y),mul(UR[1],z_n),mul(nh,mh(BR,y)))
    X=add(mul(LX,N),mul(HX,W))
    G=sub(mul(LX,HR),mul(HX,LR))
    tau=old[j];Qt=hull(old[:j]+old[j+1:])
    nt=cy*(K[1]+K[2]*(y+tau))-gamma*peval(Qt,y)
    def endpoint(T):
      b0=q2-T*q1;l0=T*q0-q1;c0=q3-T*q2
      B=[b0,l0];F=add([-c0,b0],scale(B,tau))
      P=add(scale(mul(Q,F),nt),scale(mul(Qt,add(F,mul([y,-one],B))),peval(K,tau)*cy))
      return M(mul([-T,one],mu(P)))
    e0,e1,e2=[endpoint(i*one)for i in range(3)]
    r=(e2-2*e1+e0)/2
    assert len(X)==4 and len(G)==5
    return [e0,e1-e0-r,r],X,G

 return once


def terminal_minors(A,j):
    old=[one,A,2*A-one];tau=old[j]
    Qt=hull(old[:j]+old[j+1:]);Q=mul(Qt,[-tau,one])
    q0,q1,q2,q3=[M([zero]*k+Q)for k in range(4)]
    l=[-q1,q0];b=[q2,-q1];c=[q3,-q2]
    J=[]
    for k in range(3):
        F=mu([zero]*k+Qt)
        J.append([M([zero]+F),-M(F)])
    A0,A1,A2=J
    return add(mul(l,A1),mul(b,A0)),add(mul(l,A2),mul(c,A0)),sub(mul(b,A2),mul(c,A1))
def root(P):
    sep(P[-1])
    return [tighten(P,A) or A for A in cover(P,140)]
quo=u["quo"]
def cross(a,b):
 return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def dot(a,b):
 return sum(x*y for x,y in zip(a,b))
def col(A,j):
 return list(zip(*terminal_minors(A,j)))
def proj(A,j):
 X,Y,Z=col(A,j)
 return dot(cross(X,Y),Z)
def check(A,j):
 F,G,H=col(A,j)
 lists=[cross(F,G),cross(F,H),cross(G,H)]
 r=max(lists,key=lambda x:max(margin(v)for v in x))
 assert max(margin(v)for v in r)
 m,v,w=r
 old=[one,A,2*A-one];tau=old[j]
 d=tau*w-v;yh=m+tau*v
 k,c=u["ap"]["old_data"](A)
 g=sep(k[2]*(c[1]+one/3))
 ch=c[0]*d+c[1]*yh
 P=ch*((k[1]+tau*k[2])*d+k[2]*yh)
 i,jj=old[:j]+old[j+1:]
 P-=g*(yh-i*d)*(yh-jj*d)
 P-=peval(k,tau)*w*ch
 return P,d,yh


def leading_bank():
    from sympy import Poly, symbols, cancel, expand, integrate, interpolate
    a,x,T=symbols("a X T")
    b=2*a-1
    old=(1,a,b)
    D=a**3-7*a*a+10*a-2
    S=a*a-4*a+2
    e=4*a**3-24*a*a+39*a-17
    h=3*a-5
    H=(a-3)*(a-2)**2*(a-1)**3
    K=expand(-1+2*x-x*x/2-h*(x-1)*(x-a)/D)
    J=lambda P:integrate(P,x)
    Kp=Poly(K,x)
    t=2*Kp.nth(2)/3-1
    C=1+Kp.nth(1)+t+t*(x-1)/(2*K.subs(x,a))+2*Kp.nth(2)*x/3
    gamma=H/(3*S*D**2)
    Kn=cancel(2*D*K)
    Cn=cancel(3*S*D*C)
    fn=expand(J(Kn)-Kn)
    Q=(x-1)*(x-a)*(x-b)
    PX=Poly(h*(x*x-2*(a+1)*x)+4*a**3-18*a*a+26*a-12,x)
    ell0,bb0=symbols("ell bb")
    coeff=[]
    for i in range(5):
        R=x**i
        F=interpolate([(z,cancel(R.subs(x,z)/K.subs(x,z))) for z in old],x)
        U=cancel((K*F-R)/Q)
        B=Poly(cancel((2*H*e/D)*(C*U/gamma-F)),x)
        expr=(ell0*(PX.nth(2)*B.nth(0)-B.nth(2)*PX.nth(0)+4*e*B.nth(2))
              +bb0*(PX.nth(1)*B.nth(2)-B.nth(1)*PX.nth(2)))
        L=Poly(cancel(expr/e),ell0,bb0,a)
        assert L.degree(a)<=6
        coeff.append([L.as_expr().coeff(v) for v in (ell0,bb0)])
    m=symbols("m0:9")
    def fm(P,j=0):
        return sum(c*m[i+j] for (i,),c in Poly(P,x).terms())
    def dt(P):
        F=J(P)-P
        return fm(F,1)-T*fm(F)
    q0,q1,q2,q3=[fm(Q,j) for j in range(4)]
    ell=T*q0-q1
    bt=q2-T*q1
    c0=q3-T*q2
    nr=[];kr=[]
    for j,tau in enumerate(old):
        Qt=cancel(Q/(x-tau))
        b0=bt+tau*ell
        scale0=(D,D*S,S)[j]
        kt=cancel(Kn.subs(x,tau)/scale0)
        n2=cancel(-3*S*D*Poly(fn,x).nth(3)/scale0)
        E2=Poly(expand(n2*(b0*dt(x*Q)+(-c0+tau*bt)*dt(Q))+
                       kt*Poly(Cn,x).nth(1)*(ell*dt(Q)+b0*dt(Qt))),T,a)
        assert E2.degree(T)==2 and E2.degree(a)==(9,7,10)[j]
        nr.append(n2);kr.append(kt)
    def enc(P):
        return [int(c.p)*one/int(c.q) for c in reversed(Poly(P,a,domain="QQ").all_coeffs())]
    return [[enc(v) for v in B] for B in coeff],[enc(z) for z in nr],[enc(z) for z in kr],enc(Poly(Cn,x).nth(1))


def guard_old():
    fixed=rows_fixed(zero)
    for j in range(3):
        def fn(y,k):
            P,X,G=fixed(y,j)
            return syl(P,X if k==1 else G)
        A=itp(18,lambda y:fn(y,1));B=itp(16,lambda y:fn(y,2))
        sep(A[-1]);sep(B[-1])
        assert margin(syl(A,B))>Ball.unit
    print("Sealed a=0 has coprime (18,16) projections for all three literal old penultimates.",flush=True)


def guard_terminal():
    counts=[]
    for j in range(3):
        P=itp((12,9,9)[j],lambda A:proj(A,j),(-127*one/32,one/2))
        roots=root(P)
        for A in roots:
            F,_,_=check(A,j)
            assert margin(F)>Ball.unit//(1<<21)
        counts.append(len(roots))
    assert counts==[6,5,5]
    print("Endpoint T-polynomial: 6+5+5 old-root boxes all cut by the homogeneous kernel read (>2^-21).",flush=True)


def guard_y():
    bank,nr,kr,cn1=leading_bank()
    def leading(alpha,j):
     old=[one,alpha,2*alpha-one];Qt=hull(old[:j]+old[j+1:]);Q=mul(Qt,[-old[j],one])
     q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
     el=[-q1,q0];bt=[q2,-q1];ct=[q3,-q2]
     b0=add(bt,scale(el,old[j]));cc=sub(scale(bt,old[j]),ct)
     def dv(P):
      F=mu(P)
      return [M([zero]+F),-M(F)]
     V=dv(Q);W=dv([zero]+Q);U=dv(Qt)
     O=add(scale(add(mul(b0,W),mul(cc,V)),peval(nr[j],alpha)),
           scale(add(mul(el,V),mul(b0,U)),peval(kr[j],alpha)*peval(cn1,alpha)))
     d0=[peval(hh[0],alpha)for hh in bank]
     d1=[peval(hh[1],alpha)for hh in bank]
     G=add(mul(el,[sum(t*x for t,x in zip(R,d0))for R in (u["R0"],u["R1"],u["R2"])]),
           mul(bt,[sum(t*x for t,x in zip(R,d1))for R in (u["R0"],u["R1"],u["R2"])]))
     return O,el,G
    counts=[]
    for j in range(3):
        row=[]
        for i in (1,2):
            def pp(A):
                E,ell,F=leading(A,j)
                return syl(E,(ell,F)[i-1])
            P=itp(((13,11,14),(43,37,46))[i-1][j],pp)
            sep(P[-1])
            az=root(P)
            row.append(len(az))
            for A in az:
                fixed=rows_fixed(A)
                margin_best=0
                for y0 in (zero,one,-one,2*one):
                    E,X,G=fixed(y0,j)
                    try:
                        d=syl(E,G)
                    except AssertionError:
                        continue
                    margin_best=max(margin_best,margin(d))
                    if margin_best>Ball.unit//(1<<22):
                        break
                assert margin_best>Ball.unit//(1<<22)
        counts.append(row)
    assert counts==[[7,15],[3,9],[6,20]]
    print("Fixed-a y-projection: 16+44 leading-coefficient root boxes all cut by rational probes (>2^-22).",flush=True)


guard_old()
guard_terminal()
guard_y()
