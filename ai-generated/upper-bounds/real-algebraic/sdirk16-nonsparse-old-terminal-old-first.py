#!/usr/bin/env python3
"""Old first and non-old second, in the no-paid-kernel chart."""

from pathlib import Path
from runpy import run_path
from sys import argv
assert __debug__

def fresh_terminal_symbolics():
    from sympy import QQ, Poly, symbols, cancel, div
    from sympy.polys.rings import ring
    P,q0,q1,q2,q3,z,t,T,X,l0,l1,h0,h1,k0,k1,k2,d,Y=ring(
        "q0,q1,q2,q3,z,t,T,X,l0,l1,h0,h1,k0,k1,k2,d,Y",QQ)
    K=lambda x:k0+k1*x+k2*x*x
    o2,o1,o0=q1*q1-q0*q2,q0*q3-q1*q2,q2*q2-q1*q3
    O=lambda x:o2*x*x+o1*x+o0
    D=q2-(T+z)*q1+z*T*q0;N=q3-(T+z)*q2+z*T*q1
    L=l0+l1*z;H=h0+h1*z;u=K(z)*L-(z-t)*(z-d)*H
    F=D*X-N;B=q2-T*q1+X*(T*q0-q1)
    Ft=(q2-(T+t)*q1+t*T*q0)*X-(q3-(T+t)*q2+t*T*q1)
    qt=X*X+d*X+Y;Q=(X-t)*qt
    n=L*(k1+k2*(z+t))-(z-d)*H
    E=qt*(u*(t-z)*(t*D-N)*O(X)+(K(t)*O(z)*L-u*O(t))*(X-z)*F)
    E0=n*Q*Ft+K(t)*L*qt*(Ft+(z-X)*B)
    assert E==O(z)*(t-z)*E0 and E0.degree(z)==2 and E0.degree(T)==1

    # Complementary primitive's common zero is structural, not an interval guess.
    a,X=symbols("a X");b=4-a;s=a*b/2-1;g=1/(3*s);cp=-(s+2)/(3*s)
    K=-X*X/2+2*X-1;Q=(X-1)*(X-a)*(X-b)
    R=-X**4/8+2*X**3/3-X**2/2
    F=Poly(sum(cancel(R.subs(X,i)/(K.subs(X,i)*Q.diff(X).subs(X,i)))*
               div(Q,X-i,X)[0] for i in (1,a,b)),X)
    U,r=div(K*F.as_expr()-R,Q,X,domain=QQ.frac_field(a));assert r==0
    U=Poly(U,X)
    beta=F.eval(a)-a
    l0=F.nth(1)+a*F.nth(2)-1+a*cp+(a+2)*beta*cp;l1=F.nth(2)-beta*cp
    h0=U.nth(0)+a*g+(a+2)*beta*g;h1=U.nth(1)-beta*g
    assert cancel(l1*h0-h1*l0+(a**3-9*a*a+18*a-6)*
                  (3*a**4-28*a**3+69*a*a-60*a+18)/(72*(a*a-4*a+2)**3))==0


def fresh_terminal():
    from itertools import permutations
    fresh_terminal_symbolics()
    base=Path(__file__).resolve().parent
    provider=run_path(str(base/"sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
    u,_,Ball,_=provider["setup"](1536)
    one,zero,peval,sep,margin,hull,add,mul,scale,sub,quo,M,mu,cover,tighten=(
        u[k]for k in ("one","zero","peval","sep","margin","hull","add","mul",
                      "scale","sub","quo","M","mu","cover","tighten"))
    basis=[u[k]for k in ("R0","R1","R2")]
    perms=[(p,(-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4)))
           for p in permutations(range(4))]
    def resultant(P,R):
        mat=[[[zero]]*i+v[::-1]+[[zero]]*(1-i)for v in (P,R)for i in range(2)]
        out=[zero]
        for perm,sgn in perms:
            v=[one]
            for i,j in enumerate(perm):v=mul(v,mat[i][j])
            out=add(out,scale(v,sgn))
        return out
    def Delta(P):
        f=mu(P)
        return [M([zero]+f),-M(f)]
    def J(P):return [zero]+[v/(j+1)for j,v in enumerate(P)]
    def roots(P,bits):
        sep(P[-1])
        return [tighten(P,x)or x for x in cover(P,bits)]

    affine=[(i,a)for i,coef in enumerate(((1,-7,4),(-6,45,-90,60,-14,1),(-9,23,-14,2)))
            for a in roots([one*c for c in coef],120)]
    comp=[(1,a)for a in roots([one*c for c in (-6,18,-9,1)],120)]
    assert [sum(i==j for i,_ in affine)for j in range(3)]==[2,5,3] and len(comp)==3
    families=(affine,[(1,2*one),(0,3*one)],comp)
    for kind,olds in enumerate(families):
        zboxes=0;base_boxes=[];ordinary=[];base_cuts=[]
        for i,a in olds:
            old=(one,a,4*one-a if kind==2 else 2*a-one)
            y=old[i];Q=hull(old);Qy=hull(old[:i]+old[i+1:])
            if kind==2:
                K=[-one,2*one,-one/2];s=sep(peval(K,a))
                C=[(5*s+2)/(3*s),-(s+2)/(3*s)];gamma=one/(3*s)
            else:
                K,C=u["ap"]["old_data"](a)
                gamma=zero if kind==1 else sep(K[2]*(C[1]+one/3))
            assert peval(C,y).contains0()
            seed=[]
            for j,x in enumerate(old):
                P=hull(old[:j]+old[j+1:])
                seed.append(scale(P,one/sep(peval(K,x)*peval(P,x))))
            def model(R):
                F=add(*(scale(p,peval(R,x))for p,x in zip(seed,old)))
                return F,quo(sub(mul(K,F),R),Q)
            def pair(R,source="T"):
                F,U=model(R);beta=peval(F,y)-(y if source=="X"else zero)
                nu=[-y-2,one]
                L=sub([F[1]+y*F[2],F[2]],scale(nu,beta*C[1]))
                H=sub(U,scale(nu,beta*gamma))
                if source=="X":L=add(L,[-one+y*C[1]]);H=add(H,[y*gamma])
                if source=="Q":H=add(H,[one])
                return L,H
            L,H=pair(J(Q),"Q") if kind==1 else pair(J([zero]+K),"X")
            pivot=L[1]*H[0]-H[1]*L[0]
            if kind==2:
                assert pivot.contains0()
                zb=-L[0]/sep(L[1]);L,H=[L[1]],[H[1]]
            else:sep(pivot)
            bank=[pair(R)for R in basis]
            q=[M([zero]*j+Q)for j in range(4)]
            O=[q[2]**2-q[1]*q[3],q[0]*q[3]-q[1]*q[2],q[1]**2-q[0]*q[2]]
            D=[[q[2],-q[1]],[-q[1],q[0]]]
            N=[[q[3],-q[2]],[-q[2],q[1]]]
            def third(z,T,left,right,d):
                f=sub(scale(mul([-y,one],K),left),scale(Q,right))
                JF=J(f);Ff,_=model(JF)
                R=u["RT"](T);Fr,_=model(R)
                fy,ry=peval(Ff,y),peval(Fr,y)
                cd=ry*(left*(d-y)-peval(Ff,d))+fy*peval(Fr,d)
                W0=add(scale(sub(f,JF),ry),scale(R,fy))
                W1=sub(scale(add(Ff,[left*y,-left]),ry),scale(Fr,fy))
                uz=left*peval(K,z)-right*peval(Qy,z)
                cut=add(scale(W0,left*peval(O,z)),scale(mul(O,W1),uz))
                assert len(cut)<=5
                dd=peval([peval(v,z)for v in D],T)
                nn=peval([peval(v,z)for v in N],T)
                cw=sum(c*nn**j*dd**(4-j)for j,c in enumerate(cut))
                return margin(cd),margin(cw)
            def dt(P,v):
                return add(Delta(mul(P,v[0])),[zero]+Delta(mul(P,v[1])))
            terminal=[sub(mul(l,H),mul(h,L))for l,h in bank]
            for k,tau in enumerate(old):
                if k==i:continue
                Qt=hull(old[:k]+old[k+1:]);d=old[3-i-k];kt=sep(peval(K,tau))
                B=([q[2],-q[1]],[-q[1],q[0]])
                Ft=([-peval(N[0],tau),peval(D[0],tau)],[-peval(N[1],tau),peval(D[1],tau)])
                A=dt(Q,Ft)
                J0=dt(Qt,[sub(f,[zero]+b)for f,b in zip(Ft,B)])
                J1=dt(Qt,B)
                n=sub(mul(L,[K[1]+K[2]*tau,K[2]]),mul([-d,one],H))
                ending=[add(scale(n,v),scale(mul(L,[w,x]),kt))for v,w,x in zip(A,J0,J1)]
                f=resultant(terminal,ending)
                assert len(f)==(5 if kind==2 else 9)
                zs=roots(f,112);zboxes+=len(zs)
                for z in zs:
                    p,r=[[peval(v,z)for v in f0]for f0 in (terminal,ending)]
                    if margin(p[-1])<margin(r[-1]):p,r=r,p
                    for T in roots(p,105):
                        if peval(r,T).contains0():
                            ordinary.append(third(z,T,peval(L,z),peval(H,z),d))
                if kind==2:
                    # Keep the second response unknown at the common zero.
                    lp,hp=zip(*[(peval(l,zb),peval(h,zb))for l,h in bank])
                    E0=[(K[1]+K[2]*(zb+tau))*v+kt*(w+zb*x)for v,w,x in zip(A,J0,J1)]
                    E1=scale(A,d-zb)
                    f=add(mul(E0,lp),mul(E1,hp));assert len(f)==5
                    Ts=roots(f,112);base_boxes.append(len(Ts))
                    for T in Ts:
                        reads=((peval(lp,T),peval(hp,T)),(peval(E1,T),-peval(E0,T)))
                        l,h=max(reads,key=lambda v:margin(v[0]))
                        if not margin(l):
                            assert any(margin(v[1])for v in reads)
                            continue
                        base_cuts.append(third(zb,T,l,h,d))
        expected=((98,98,0),(20,20,0),(12,12,14))[kind]
        assert (zboxes,len(ordinary),len(base_cuts))==expected
        assert base_boxes==([4,2,2,2,2,2]if kind==2 else [])
        limits=((-5,-30),(1,-32),(1,-24))[kind]
        for c in ordinary+base_cuts:
            assert all(v>Ball.unit*2**e if e>=0 else v>Ball.unit//2**(-e)
                       for v,e in zip(c,limits))
        print(("Affine regular","Affine zero scale","Complementary")[kind],
              "fresh terminal / old first:",zboxes,"second-clock boxes,",
              len(ordinary),"+",len(base_cuts),"both third rows cut.",flush=True)


if __name__=="__main__" and argv[1:]==["--fresh-terminal"]:
    fresh_terminal()
    raise SystemExit

ap=run_path(str(Path(__file__).resolve().parent/"sdirk16-nonsparse-affine-old-pair.py"))
p=ap["p"]
Ball,one,zero,cover,RT,peval,margin,K0,C0,sep,hull,add,scale,mul,M,mu=(p[k]for k in
    ("Ball","one","zero","cover","RT","peval","margin","K","C","sep","hull","add","scale","mul","M","mu"))
old_data=ap["old_data"]
R0,R1,R2,VT,J,det=(p["prior"][k]for k in ("R0","R1","R2","VT","JN","det"))
DS=ap["quotient"]
def corr(old,K,R):
    return add(*(scale(Q,peval(R,r)/(sep(peval(K,r))*sep(peval(Q,r))))
                 for Q,r in zip((hull([v for j,v in enumerate(old)if j!=i])
                                 for i in range(3)),old)))
def sb(A,B):return add(A,scale(B,-1))
def last_cuts(old,K,C,gamma,yi,ti,z,u):
    y,T,d=(old[i]for i in (yi,ti,3-yi-ti))
    Hb=hull(old)
    def B(R):return peval(R,y)/sep(peval(K,y))
    Vz=peval(K,z)-u
    Zz=-(1+(z-y-2)*peval(C,z))*Vz+(z-y-2)*gamma*peval(Hb,z)
    def G2(R):
        return u*peval(corr(old,K,R),z)-peval(R,z)-B(R)*Zz
    r=RT(T);U=VT(T);bR=sep(B(r))
    RS=(R0,R1,R2)
    polD=[peval(U,y)*peval(q,d)-peval(q,y)*peval(U,d)for q in RS]
    polG=[peval(U,y)*G2(q)-peval(q,y)*G2(U)for q in RS]
    mas=(peval(polG,d),det([polD[::-1]+[zero],[zero]+polD[::-1],
                            polG[::-1]+[zero],[zero]+polG[::-1]]))
    w0=sep(G2(U))
    RH=[add(scale(q,w0),scale(U,-G2(q)))for q in RS]
    br=[B(q)for q in RH]
    GG=[add(scale(q,bR),scale(r,-b))for q,b in zip(RH,br)]
    qb=[peval(q,d)for q in GG]
    tau=-(qb[1]+T*qb[2])/sep(qb[2])
    HH=hull(old+[z,tau])
    w=M([zero]+HH)/sep(M(HH))
    f=sb(mul([-y,one],K),scale(Hb,(z-y)*Vz/sep(peval(Hb,z))))
    jF=J(f);FJ=corr(old,K,jF)
    FT=corr(old,K,r);bJ=B(jF)
    def third(xs,ii):
        for i,w in enumerate(xs):
            for v in xs[:i]:sep(w-v)
        def D(i):return sep(M(hull([v for j,v in enumerate(xs)if j!=i])))
        lam=u*D(3)
        out=[]
        for i in ii:
            w=xs[i];q=lam/D(i)
            out.append(bR*(peval(mu(f),w)+q*(w-y-peval(FJ,w)))
                       +bJ*(q*peval(FT,w)-peval(r,w)))
        return out
    fresh=third(old+[z,tau,w],[3-ti-yi,5])
    G=add(GG[0],scale(GG[1],d),scale(GG[2],d*d))
    B0=-peval(br,d)
    H=hull(old+[z])
    H0=hull([v for i,v in enumerate(old)if i!=ti]+[z])
    rr=peval(G,T)
    ratio=-u/sep(peval(K,T))
    n0,n1,n2=[M([zero]*j+H)for j in range(3)]
    r0,r1,r2=[rr*(M([zero]*j+H0)+ratio*M([zero]*j+Hb))-B0*peval(H0,T)*T**j
              for j in range(3)]
    den=sep(n0*r1-n1*r0)
    p0=(n1*r2-n2*r1)/den
    p1=(n2*r0-n0*r2)/den
    delta=p1*p1-4*p0
    if delta.hi<0:return mas,fresh,[]
    S=p["square_root"](delta)
    w,h=(-p1-S)/2,(-p1+S)/2
    return mas,fresh,third(old+[z,w,h],[4,5])

out=[[[],[],[],[]]for _ in range(3)]
def frame(old,K,C,yi,ti,kind):
    y,T,d=(old[i]for i in (yi,ti,3-yi-ti))
    R=RT(T)
    gam=zero if kind==2 else sep(K[2]*(C[1]+one/3))
    A=add([one],mul([-y-2,one],C))
    def build(R):
        F=corr(old,K,R)
        u1=K[2]*F[2]-R[4]
        u0=K[1]*F[2]+K[2]*F[1]-R[3]+u1*sum(old)
        return F,[u0,u1]
    F,U=build(R)
    b=sep(peval(F,y))
    P=DS(sb(F,scale(A,b)),[-y,one])
    B=sb(U,scale([-y-2,one],gam*b))
    if kind==2:
        FJ,UJ=build(J(hull(old)))
        v=peval(FJ,y)
        Q=DS(sb(FJ,scale(A,v)),[-y,one])
        D=add(UJ,[one])
    else:
        FJ,UJ=build(J([zero]+K))
        v=peval(FJ,y)-y
        Q=DS(add(FJ,[zero,-one],scale(C,y),scale(A,-v)),[-y,one])
        D=add(UJ,[y*gam],scale([-y-2,one],-v*gam))
    proj=sb(mul(P,D),mul(Q,B))
    assert len(proj)==3
    zz=cover(proj,105)
    assert len(zz)==2
    for z in zz:
        u0,u1=peval(P,z),peval(Q,z)
        assert margin(u0) or margin(u1)
        V=peval(hull([v for i,v in enumerate(old)if i!=yi]),z)*(peval(B,z)/u0 if margin(u0)>margin(u1) else peval(D,z)/u1)
        u=peval(K,z)-V
        for v in old:sep(z-v)
        sep(u)
        ma,fr,ol=last_cuts(old,K,C,gam,yi,ti,z,u)
        for a,v in zip(out[kind],([ma[0]],[ma[1]],fr,ol)):a.extend(v)
    return len(zz)
def run():
    counts=[[],[],[]]
    for a in cover([Ball.fromval(j)for j in (-6,18,-9,1)],114):
        kk=sep(peval(K0,a));old=[one,a,4*one-a]
        C=[C0(zero,kk),C0(one,kk)-C0(zero,kk)]
        for ti in (0,2):counts[0].append(frame(old,K0,C,1,ti,0))
    for yi,poly in enumerate(((1,-7,4),(-6,45,-90,60,-14,1),(-9,23,-14,2))):
        for a in cover([Ball.fromval(j)for j in poly],114):
            K,C=old_data(a)
            for ti in range(3):
                if ti!=yi:counts[1].append(frame([one,a,2*a-1],K,C,yi,ti,1))
    for aa,yi in ((2,1),(3,0)):
        a=Ball.fromval(aa);K,C=old_data(a)
        for ti in range(3):
            if ti!=yi:counts[2].append(frame([one,a,2*a-1],K,C,yi,ti,2))
    assert list(map(sum,counts))==[12,40,8]
    for n,values in zip((12,40,8),out):
        assert list(map(len,values))==[n,n,2*n,2*n]
        for col,(num,den) in zip(values,((32,1),(1<<24,1),(4,1),(1,8))):
            assert min(map(margin,col))>num*Ball.unit//den
    print("Old first, non-old second, old terminal: 12+40+8 frames; "
          "120 masked endpoint and 240 unmasked third-row cuts.")
if __name__=="__main__":run()
