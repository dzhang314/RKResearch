#!/usr/bin/env python3
"""Complementary side terminal mask after two non-old first rows."""


from pathlib import Path
from runpy import run_path
assert __debug__
base=Path(__file__).resolve().parent
u=run_path(str(base/"sdirk16-nonsparse-masked-one-two-fresh.py"))
p,ap=u["p"],u["ap"]
Ball,one,zero,peval,sep,margin,cover,RT,add,mul,scale,sub,xap,xsc,xneg,xmul,detpoly,syl,quo,at=(
 u[k]for k in ("Ball","one","zero","peval","sep","margin","cover","RT","add","mul","scale",
               "sub","xap","xsc","xneg","xmul","detpoly","syl","quo","at"))
M,hull,mu,K=(p[k]for k in ("M","hull","mu","K"))
R0,R1,R2,V0,V1=(p["prior"][k]for k in ("R0","R1","R2","V0","V1"))
xm=ap["xm"]
def xp(x):return [-x,one]
def cv(p):return [[u]for u in p]
def ep(F,x):
    p=F[-1]
    for v in F[-2::-1]:p=add(mul(p,x),v)
    return p
def bmodel(F):
    r0,r1,r2,r3,r4=F;Rs=add(*F)
    u0=scale(add(r1,r2,scale(r3,-1),scale(r4,-9),scale(Rs,-3)),-one/2)
    u1=scale(add(r2,scale(r3,5),scale(r4,19),Rs),-one/2)
    return [sub(scale(u0,5),scale(add(r3,scale(r4,5),Rs),2)),
         add(scale(u1,5),scale(u0,-1),scale(r3,2),scale(r4,8)),
         add(scale(u1,-1),scale(r4,2))]
def arrays():
    a=[zero,one];b=[4*one,-one]
    r=mul(a,b);s=sub(scale(r,one/2),[one])
    Q2=xmul([[-one],[one]],[scale(b,-1),[one]])
    Q=xmul(Q2,[scale(a,-1),[one]])
    q=[xm(Q,i)for i in range(4)]
    m=[xm(Q2,i)for i in range(3)]
    y=[[zero],[one]];z=[[-one/2],[3*one/2]]
    U=xap([q[2]],xsc(xap(y,z),scale(q[1],-1)),xsc(xmul(y,z),q[0]))
    W=xap([q[3]],xsc(xap(y,z),scale(q[2],-1)),xsc(xmul(y,z),q[1]))
    u0=xap([m[1]],xsc(z,scale(m[0],-1)))
    u1=xap([m[2]],xsc(z,scale(m[1],-1)))
    u2=xap([xm(Q2,3)],xsc(z,scale(m[2],-1)))
    u3=xap([xm(Q2,4)],xsc(z,scale(xm(Q2,3),-1)))
    A=xap(xmul(u1,u1),xneg(xmul(u0,u2)))
    B=xap(xmul(u1,u2),xneg(xmul(u0,u3)))
    C=xap(xmul(u2,u2),xneg(xmul(u1,u3)))
    five=[[5*one],[-one]]
    fC=xsc(xmul(five,[sub(a,[4*one]),[one]]),[one/2])
    fB=xap([[-2*one],[2*one]],xsc(xmul(five,[[-2*one],a]),[-one/2]))
    fA=xap(xmul(five,[scale(a,-1),sub(scale(a,2),[one])]),
           xsc(xmul([[-one],[one]],[a,[one]]),[-2*one]))
    Mask=xap(xmul(fC,C),xmul(fB,B),xmul(fA,A))
    return Mask,U,W
def card(a,y,z):
    b=4-a
    Q=hull([one,a,b]);Q2=hull([one,b])
    e=hull([y,z])
    U=M(mul(Q,e));W=M([zero]+mul(Q,e))
    N=U*M([zero]+mul(Q2,[-z,one]))-W*M(mul(Q2,[-z,one]))
    def om(t):
        f=mul(Q,[-t,one]);x,y,z=(M([zero]*i+f)for i in range(3))
        return y*y-x*z
    s=(a*b-2)/2
    HC=lambda w:(5-w)*s-2*(w-1)
    res=(5-y)*(y-b)*om(z)/2-HC(y)*N
    return res,om(y),om(z)
def terminal_parts(a,y,z):
    b=4-a;r=a*b
    s=(r-2)/2;h=3*s
    R=RT(a);r0,r1,r2,r3,r4=R;Rs=sum(R)
    F=[r0+r*(r3+5*r4+Rs),r1-(r+4)*r3-(4*r+20)*r4-4*Rs,r2+5*r3+(21-r)*r4+Rs]
    U=[-(r1+r2-r3-9*r4-3*Rs)/2,-(r2+5*r3+19*r4+Rs)/2]
    HC=lambda t:(5-t)*s-2*(t-1)
    AZ=h+(z-y-2)*HC(z)
    BT=HC(y)*peval(U,y)-peval(F,y)
    Qz=(z-1)*(z-a)*(z-b)
    g=h*peval(F,z)+BT*AZ
    q=g*peval(K,z)-Qz*(h*peval(U,z)+BT*(z-y-2))
    return q,g,h,HC(y)

def terminal(a,y,z):
    q,g,h,HC=terminal_parts(a,y,z)
    _,Oy,Oz=card(a,y,z)
    return HC*Oy*q+g*h*peval(mu(K),y)*Oz

def symbolic_guards():
    u["formal_guards"]()
    import sympy as S
    a,y,A,B,C=S.symbols("a y A B C")
    b=4-a;s=(a*b-2)/2
    H=(5-y)*s-2*(y-1)
    Kdd=2-(y+a)/2
    assert S.expand((y-1)*(y-b)-H*Kdd-s*(5-y)*(y-b)/2)==0
    N=B-(a+y)*A
    Om=C-a*B+a*a*A
    c=(5-y)*(y-b)/2
    small=c*C+(2*(y-1)-(5-y)*(a*y-2)/2)*B+((5-y)*(2*a*y-a-y)-2*(y-1)*(a+y))*A
    assert S.expand(c*Om-H*N-small)==0

def old_penultimate():
    Mask,_,_=arrays()
    assert len(Mask)==5 and all(len(p)<=4 for p in Mask)
    a=[zero,one];b=[4*one,-one]
    coeff=lambda t:[add([u],scale(t,v),scale(mul(t,t),w))for u,v,w in zip(R0,R1,R2)]
    BT=bmodel(coeff(a))
    VT=[add([u],scale(a,v))for u,v in zip(V0,V1)]
    for idx,(tau,d) in enumerate((([one],b),(b,[one]))):
        Rtau=coeff(tau)
        vd=ep(VT,d);rd=ep(Rtau,d)
        aa=cover(vd,120)
        assert len(aa)==(5 if idx==0 else 1)
        assert min(margin(peval(rd,x))for x in aa)>64*Ball.unit
        BP=bmodel(xap(xsc(Rtau,vd),xneg(xsc(VT,rd))))
        shift=sub(mul(BT[2],BP[1]),mul(BT[1],BP[2]))
        rr=cover(shift,125)
        zz=[]
        for x in rr:
            c=at(BP,x)
            delta=c[1]*c[1]-4*c[0]*c[2]
            if delta.hi<0:continue
            D=p["square_root"](delta)
            y,z=[(-c[1]+sgn*D)/(2*sep(c[2]))for sgn in (-1,1)]
            zz.extend((card(x,y,z)[0],card(x,z,y)[0]))
        assert (len(rr),len(zz))==((5,8) if idx==0 else (3,6))
        assert min(map(margin,zz))>Ball.unit//64

        proj=detpoly(syl(BP,Mask))
        assert len(proj)==(27 if idx==0 else 19)
        if idx==0:
            bad=[-14*one,6*one,3*one,-one]
            proj=quo(proj,bad)
            ic=cover(bad,125)
            assert len(ic)==3
            for x in ic:
                sep(peval(proj,x));sep(peval([6*one,6*one,-3*one],x))
                sep(x*(4-x)-2)
        rr2=cover(proj,128)
        cc=[]
        for x in rr2:
            q=at(BP,x);Q=at(Mask,x)
            for y in cover(q,108):
                if not peval(Q,y).contains0():continue
                z=(3*y-1)/2
                datum=[x-one,x-2,x-3,x*(4-x)-2,y-one,y-x,y+x-4,z-one,z-x,z+x-4]
                assert all(margin(v)for v in datum)
                cc.append(terminal(x,y,z))
        assert (len(rr2),len(cc))==((23,23) if idx==0 else (16,16))
        assert min(map(margin,cc))>2*Ball.unit
        print("Complementary side terminal mask, old penultimate",idx,":",
              len(aa),"model guards,",len(zz),"zero-tap and",len(cc),"linked terminal cuts.")


def shifted_mu_at_a(Q,j,a):
    Qj=Q
    for _ in range(j):Qj=xmul(Qj,[scale(a,-1),[one]])
    J=[[zero]]+[scale(x,one/(k+1))for k,x in enumerate(Qj)]
    F=xap(J,xneg(Qj))
    return add(xm(F,1),mul(scale(a,-1),xm(F)))

def non_old_zero_tap():
    a=[zero,one];b=[4*one,-one];r=mul(a,b);s=sub(scale(r,one/2),[one])
    Q2=xmul([[-one],[one]],[scale(b,-1),[one]])
    Q=xmul(Q2,[scale(a,-1),[one]])
    d0,e0,e1=[shifted_mu_at_a([[zero]]*i+Q2,0,a)for i in range(3)]
    R=[add([u],scale(a,v),scale(mul(a,a),w))for u,v,w in zip(R0,R1,R2)]
    r0,r1,r2=bmodel(R)
    pivots=cover(r2,125)
    assert len(pivots)==2
    assert min(margin(peval(r1,x))for x in pivots)>2*Ball.unit
    C0=add(scale(s,5),[2*one]);C1=add(scale(s,-1),[-2*one])
    fg0=scale(add(mul(r2,add([5*one],b)),r1),one/2)
    L3=add(mul(r2,[-one,5*one/2]),scale(mul(a,r1),one/2))
    G3=add(mul(r2,[-3*one,9*one]),mul(r1,[one,2*one]))
    H0=sub(mul(e0,G3),mul(e1,L3))
    H1=sub(mul(e1,fg0),mul(d0,G3))
    H2=sub(mul(d0,L3),mul(e0,fg0))
    HH=[H0,H1,H2]
    D=ep(HH,a)
    n1=add(H1,scale(mul(a,H2),2)); n2=H2
    Xma=[scale(a,-1),[one]]
    m=[xm(xmul(Q2,HH),j)for j in range(3)]
    var=sub(mul(m[0],m[2]),mul(m[1],m[1]))
    F=xap(xmul([C0,C1],xap([n1],xsc(Xma,n2))),
           xsc(xmul([[5*one],[-one]],[scale(b,-1),[one]]),scale(D,one/2)))
    cut=xm(xmul(xmul(Q,[scale(m[1],-1),m[0]]),F))
    assert len(D)==8 and len(var)==13
    dd=cover(D,120)
    vv=cover(var,120)
    assert len(dd)==3 and len(vv)==8
    assert min(max(margin(peval(n1,x)),margin(peval(n2,x)))for x in dd)>Ball.unit//2
    assert min(margin(peval(cut,x))for x in vv)>Ball.unit//16
    print("Complementary side terminal mask, non-old penultimate, zero tap: "
          "2 sum pivots, 3 singular and 8 scalar cuts.")


def rank_terminal(a,y,z):
    s=(a*(4-a)-2)/2
    q,g,h,HC=terminal_parts(a,y,z)
    Q=hull([one,a,4-a])
    Dt=mul(hull([one,4-a]),hull([y,z]))
    Dy=mul(Q,xp(z))
    Dz=mul(Q,xp(y))
    uy=h*peval(mu(K),y)
    my=lambda i:s*HC*M([zero]*i+Dt)+uy*M([zero]*i+Dy)
    mz=lambda i:q*M([zero]*i+Dz)-s*g*M([zero]*i+Dt)
    return my(1)*mz(0)-my(0)*mz(1)

def non_old_linked():
    Mask,U,W=arrays()
    u2,uw,w2=xmul(U,U),xmul(U,W),xmul(W,W)
    a=[zero,one];b=[4*one,-one]
    V=[add([u],scale(a,v))for u,v in zip(V0,V1)]
    vb=ep(V,b);v1=ep(V,[one])
    Rs=[cv(R)for R in (R0,R1,R2)]
    pB=xap(*(xsc(q,ep(F,b))for q,F in zip((u2,uw,w2),Rs)))
    p1=xap(*(xsc(q,ep(F,[one]))for q,F in zip((u2,uw,w2),Rs)))
    Et=xap(xsc(p1,vb),xneg(xsc(pB,v1)))
    Et=[quo(v,[3*one,-one])for v in Et] # b-1, an excluded collision.
    assert all(len(p)<=4 for p in Mask) and all(len(p)<=9 for p in Et)

    _,_,_,_,G,R,S=p["prior"]["box"]
    rho=R/G;sigma=S/G
    sep(rho-sigma)
    H=hull([one,rho,sigma])
    assert all(M([zero]*i+H).contains0()for i in range(3))
    assert margin(M([zero]*3+H))>Ball.unit//32
    # Exact leading-jet identities are proved by the head moments.
    for b0 in (rho,sigma):
        y=(2*b0+1)/3
        assert peval([v[3]for v in Mask],y).contains0()
        assert peval([v[8]for v in Et],y).contains0()
    proj=detpoly(syl(Mask,Et))
    assert len(proj)==45 and all(v.contains0()for v in proj[43:])
    proj=proj[:43]
    for b0 in (rho,sigma):
        for _ in range(2):
            proj=quo(proj,[b0-4,one])
    assert len(proj)==39
    for b0 in (rho,sigma):sep(peval(proj,4-b0))

    rr=cover(proj,128)
    terminal_vals=[];rank_vals=[]
    for a0 in rr:
        fm,fe=at(Mask,a0),at(Et,a0)
        if margin(fm[-1]):P0,P1=fm,fe
        else:P0,P1=fe,fm
        for y in cover(P0,108):
            if not peval(P1,y).contains0():continue
            z=(3*y-1)/2
            datum=[a0-one,a0-2,a0-3,a0*(4-a0)-2,y-one,y-a0,y+a0-4,z-one,z-a0,z+a0-4]
            assert all(margin(v)for v in datum)
            if margin(v:=terminal(a0,y,z)):
                terminal_vals.append(v)
            else:
                rank_vals.append(rank_terminal(a0,y,z))
    assert (len(rr),len(terminal_vals),len(rank_vals))==(24,16,8)
    assert min(map(margin,terminal_vals))>128*Ball.unit
    assert min(map(margin,rank_vals))>4096*Ball.unit
    print("Complementary side terminal mask, non-old penultimate, linked: "
          "16 terminal cuts and 8 uncompleted rank cuts.")

if __name__=="__main__":
    symbolic_guards()
    old_penultimate()
    non_old_zero_tap()
    non_old_linked()
