#!/usr/bin/env python3
"""Linked complementary terminal 1 and old tau: independent singular guards."""
from pathlib import Path
from runpy import run_path
base=Path(__file__).resolve().parent
u=run_path(str(base/"sdirk16-nonsparse-zero-mask-one-zero-tap.py"))
Ball,one,zero,peval,sep,margin,cover,RT,add,mul,scale,sub,xap,xsc,xneg,xmul,quo,at,M,hull,mu,K,R0,R1,R2,VT,lift,ep,bmodel,omega_polynomial=(
 u[k]for k in ("Ball","one","zero","peval","sep","margin","cover","RT","add","mul","scale","sub","xap","xsc","xneg","xmul","quo","at","M","hull","mu","K","R0","R1","R2","VT","lift","ep","bmodel","omega_polynomial"))
ap,p=u["ap"],u["p"]
def omega_data():
    a=[zero,one];b=[4*one,-one]
    R=lift(RT(one));V=lift(VT(one))
    Rd=[add([r+s],scale(a,s))for r,s in zip(R1,R2)]
    BT,BV,BD=(bmodel(P)for P in (R,V,Rd))
    Rb,Vb,Rdb=(ep(P,b)for P in (R,V,Rd))
    omega=xap(xsc(BT,Vb),xneg(xsc(BV,Rb)))
    n=xap(xsc(BT,Rdb),xneg(xsc(BD,Rb)))
    res=ap["polynomial_det"](ap["sylvester"](omega,n))
    res=quo(quo(res,Rb),Rb)
    return omega,n,res,R,V,Rb,Vb
def early_terminal(a,y):
    b=4-a;z=(3*y-1)/2;s=(a*b-2)/2
    R=RT(one);r=a*b;r0,r1,r2,r3,r4=R;Rs=sum(R)
    HC=lambda t:(5-t)*s-2*(t-1)
    Q=hull([one,a,b])
    OM=[v[0]for v in omega_polynomial(tuple([M([zero]*i+Q)]for i in range(4)))]
    oy,oz=peval(OM,y),peval(OM,z)
    ff=mu(K);fy,fz=peval(ff,y),peval(ff,z)
    cy,cz=HC(y),HC(z)
    N=cy*oy*peval(K,z)+3*s*fy*oz
    D=fy*cz*oz-fz*cy*oy
    B=[v[0]for v in bmodel(lift(R))]
    U0=-(r1+r2-r3-9*r4-3*Rs)/2;U1=-(r2+5*r3+19*r4+Rs)/2
    return (y-z)*N*(B[1]+(y+z)*B[2])+D*(3*(U0+U1*z)+(z-y-2)*peval(B,y))
def yp(*h):
    return [[one*v] for v in h]
def Yeval(P,X):
    out=[P[-1]]
    for c in P[-2::-1]:
        out=xap(xmul(out,X),[c])
    return out
def rr(model,Q,j=0):
    return ap["xm"](xmul(model,Q),j)
def rank_data():
    a=[zero,one];b=[4*one,-one]
    r=mul(a,b);s=sub(scale(r,one/2),[one]);h=scale(s,3)
    Q=[scale(r,-1),add(r,[4*one]),[-5*one],[one]]
    C=[add(scale(s,5),[2*one]),add(scale(s,-1),[-2*one])]
    m0,m1=(rr(lift(K),Q,j) for j in (0,1))
    m2=rr(Q,Q,0)
    Ap=add(mul(add(s,[2*one]),m1),m2,scale(mul(C[0],m0),-1))
    y=yp(1,1);z=yp(1,one*3/2)
    hy=Yeval(C,y);hb=ep(C,b)
    bv=psub([b],y)
    Ssum=yp(2,one*5/2)
    nu=yp(-2,one/2)
    R=lift(RT(one)); B=bmodel(R)
    Bty=Yeval(B,y);Rb=ep(R,b)
    HH=xap([B[1]],xmul(Ssum,[B[2]]))
    U0=-(RT(one)[1]+RT(one)[2]-RT(one)[3]-9*RT(one)[4]-3*sum(RT(one)))/2
    U1=-(RT(one)[2]+5*RT(one)[3]+19*RT(one)[4]+sum(RT(one)))/2
    TT=xap(xsc(Yeval([[U0],[U1]],z),[3*one]),xmul(nu,Bty))

    JK=lift(p["prior"]["JN"](K))
    JXK=lift(p["prior"]["JN"]([zero]+K))
    JQ=[[zero]]+[scale(c,one/(j+1))for j,c in enumerate(Q)]
    jb=ep(JK,b);jxb=ep(JXK,b);jq=ep(JQ,b);Brr=sub(r,[5*one/2])
    # Third b rank defect implies zero last clock coefficient on b.
    Cb=psub(xsc(xmul(bv,HH),h),xsc(TT,hb))
    Jf_b=xap(xsc(hy,sub(jxb,mul(b,jb))),xsc(bv,jq))
    BJf_b=xap(xsc(hy,[one/4]),xsc(bv,Brr))
    Eb=psub(xmul(Bty,Jf_b),xsc(BJf_b,Rb))

    my=psub([m1],xsc(y,m0))
    Cw=xap(xsc(xmul(my,HH),h),xsc(TT,Ap))
    kap=psub(xsc(hy,m0),[m2])
    cancel=psub(xsc(hy,m1),xsc(y,m2))
    Jf_w=xap(xsc(kap,sub(jxb,mul(b,s))),xsc(my,jq),xneg(xsc(cancel,sub(jb,s))))
    BJf_w=xap(xsc(kap,[one/4]),xsc(my,Brr))
    Ew=psub(xmul(Bty,Jf_w),xsc(BJf_w,Rb))
    Cw,Ew=([quo(c,s) for c in rows]for rows in (Cw,Ew))
    return (Cb,Eb),(Cw,Ew),hb,quo(Ap,s),m0,m1
def psub(A,B):return xap(A,xneg(B))
def highs(u):
    return max((i for i,v in enumerate(u)if margin(v)),default=-1)

def fourth_fresh(a,y):
    b=4-a;z=(3*y-1)/2;s=(a*b-2)/2
    HC=lambda x:(5-x)*s-2*(x-1)
    Q=hull([one,a,b])
    U,w=u["complete_pair"](a,y,z)
    L=scale([-b,one],HC(y))
    f=add(mul(L,K),scale(Q,b-y))
    Jf=p["prior"]["JN"](f)
    R=RT(one)
    BJ=peval([c[0] for c in bmodel(lift(Jf))],y)
    BT=peval([c[0] for c in bmodel(lift(R))],y)
    FJ=u["fsharp"](Jf,a,b);FR=u["fsharp"](R,a,b)
    OM=[v[0]for v in omega_polynomial(tuple([M([zero]*i+Q)]for i in range(4)))]
    left=BT*peval(mu(f),w)-BJ*peval(R,w)
    right=BT*(s*peval(L,w)-peval(FJ,w))+BJ*peval(FR,w)
    return s*HC(y)*U*U*left-3*s*peval(mu(K),y)*peval(OM,z)*right


def formal():
    import sympy as S
    x,r=S.symbols("x r")
    s=(r-2)/2
    q2=x*x-4*x+r
    Q=(x-1)*q2
    K0=-x*x/2+2*x-1
    H=(5-x)*s-2*(x-1)
    J=lambda F:S.integrate(F,x)
    for R,BR in ((J(K0),-1),(J(x*K0),S.Rational(1,4)-x),
                 (J(Q),(r/2+1)*x-3*r/2+S.Rational(1,2))):
        F=S.rem(R,Q,x)+R.subs(x,1)*q2
        U=S.cancel((K0*F-s*R)/Q)
        assert S.expand(H*U-F-s*BR)==0
    assert S.expand((Q-H*K0).subs(r,2))==0

def project_lifts(P,Q,F,n,depth,ld):
    rr=cover(F,depth)
    assert len(rr)==n
    out=[]
    for a in rr:
        A,B=at(P,a),at(Q,a)
        if not margin(A[-1]):
            A,B=B,A
        sep(A[-1])
        got=[t for t in cover(A,ld) if not margin(peval(B,t))]
        assert len(got)==1
        out.append((a,got[0]))
    return out

def collision_boxes(Hb):
    boxes=cover(Hb,110)
    assert len(boxes)==3
    for a,(lo,hi) in zip(boxes,((-3,-2),(1,2),(3,4))):
        assert lo*Ball.unit<a.lo<=a.hi<hi*Ball.unit
        sep(a-1)
        sep((a*(4-a)-2)/2)
    return boxes

def omega_guard():
    Om,Nd,F,R,V,Rb,Vb=omega_data()
    assert len(F)-1==10
    rr=cover(Rb,112)
    assert len(rr)==4
    assert min(margin(peval(at(R,a),a)) for a in rr)>64*Ball.unit
    assert min(margin(peval(Vb,a)) for a in rr)>4*Ball.unit
    b=[4*one,-one]
    Hb=[-7*one,3*one,3*one/2,-one/2]
    F=quo(F,Hb)
    assert len(F)-1==7
    for a in collision_boxes(Hb):
        sep(peval(Rb,a))
        sep(peval(F,a))
    cuts=[early_terminal(a,y) for a,y in project_lifts(Om,Nd,F,7,105,95)]
    assert min(map(margin,cuts))>128*Ball.unit
    print("Penultimate pivot: 4 terminal-model guards, 3 forbidden collision fibers, 7 terminal-row cuts.")

def rank_b(F,G,Hb):
    J=ap["polynomial_det"](ap["sylvester"](F,G))
    assert len(J)-1==30
    J0=quo(quo(J,Hb),Hb)
    assert len(J0)-1==24
    B=[v[0] for v in bmodel(lift(RT(one)))]
    for a in collision_boxes(Hb):
        b=4-a
        z=(3*b-1)/2
        sep(B[1]+(b+z)*B[2])
        sep(peval(J0,a))
    early,fourth=[],[]
    for a,Y in project_lifts(F,G,J0,10,98,89):
        y=Y+1
        cut=early_terminal(a,y)
        if margin(cut):
            early.append(cut)
        else:
            fourth.append(fourth_fresh(a,y))
    assert len(early)==4 and len(fourth)==6
    assert min(map(margin,early))>(1<<10)*Ball.unit
    assert min(map(margin,fourth))>(1<<16)*Ball.unit
    print("Old third singular prefix: 3 forbidden collision fibers, 4 terminal-row and 6 fourth-row cuts.")

def rank_w(F,G,Ap,m0,m1):
    assert len(Ap)==3
    assert (Ap[1]*Ap[1]-4*Ap[0]*Ap[2]).lo>0
    J=ap["polynomial_det"](ap["sylvester"](F,G))
    assert len(J)-1==24
    J0=quo(J,Ap)
    assert len(J0)-1==22
    bad=cover(Ap,110)
    assert len(bad)==2
    for a in bad:
        sep((a*(4-a)-2)/2)
        sep(peval(J0,a))
        y=peval(m1,a)/sep(peval(m0,a))
        assert margin(early_terminal(a,y))>(1<<13)*Ball.unit
    cuts=[early_terminal(a,Y+1)for a,Y in project_lifts(F,G,J0,14,98,89)]
    assert min(map(margin,cuts))>(1<<8)*Ball.unit
    print("Non-old third singular prefix: 2 zero-normalization and 14 regular terminal-row cuts.")

if __name__=="__main__":
    u["omega_guard"]()
    formal()
    omega_guard()
    B,W,Hb,Ap,m0,m1=rank_data()
    rank_b(*B,Hb)
    rank_w(*W,Ap,m0,m1)
