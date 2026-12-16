#!/usr/bin/env python3
"""Shared affine zero-mask third-tap and early-pencil rank guards."""
from pathlib import Path
from runpy import run_path
from sys import argv
from sympy import QQ
from sympy.polys.rings import ring

assert __debug__

# (terminal index, remaining old index) in the literal (1,a,b).
OLD_ROLES={
    ():(0,2), ('--penultimate-b',):(0,1),
    ('--side-a-penultimate-one',):(1,2), ('--side-a-penultimate-b',):(1,0),
    ('--side-b-penultimate-one',):(2,1), ('--side-b-penultimate-a',):(2,0),
}


def old_guards(a):
    return (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,a*a-4*a+2,
            4*a**3-24*a*a+39*a-17,2*a**3-14*a*a+23*a-9)


def affine(A,a,ms):
    P,X=ring("X",A.to_domain())
    G=P.ground_new
    d1,d2,d3,p2,D,S2,E,Gb=old_guards(a)
    H=d3*d2**2*d1**3
    b=2*a-1
    Qb=(X-1)*(X-G(a))
    Q=Qb*(X-G(b))
    Kn=G(D)*(-X*X+4*X-2)-2*G(p2)*Qb
    k1,k2=Kn[1,],Kn[2,]
    h=k2-3*D
    Cn=G(3*S2*D+3*S2*k1/2+S2*h+h)+G(S2*k2-h)*X
    J=lambda f:P.from_dict({(j+1,):c/(j+1)for(j,),c in f.items()})
    M=lambda f:sum(c*ms[j]for(j,),c in f.items())
    px=G(2*d2*d1*(2*a-3))-G(2*(a+1)*p2)*X+G(p2)*X*X
    return P,X,G,D,S2,E,H,Gb,b,Q,Kn,Cn,J,M,px


def saturate(poly):
    B,t=ring("a",QQ)
    outer=poly.ring if hasattr(poly.ring.domain,"ring") else None
    A=poly.ring.domain.ring if outer else poly.ring
    rows={}
    for j,v in poly.items() if outer else [((),poly)]:
        for (i,*es),c in v.items():
            rows.setdefault((j,tuple(es)),{})[(i,)]=c
    rows={j:B.from_dict(v)for j,v in rows.items()}
    orders=[]
    for cut in old_guards(t):
        count=0
        while True:
            q={j:v.div(cut)for j,v in rows.items()}
            if any(r for _,r in q.values()):break
            rows={j:v for j,(v,_) in q.items()}
            count+=1
        orders.append(count)
    out={}
    for (j,es),f in rows.items():
        for (i,),c in f.items():
            out.setdefault(j,{})[(i,*es)]=c
    return (outer.from_dict({j:A.from_dict(v)for j,v in out.items()})
            if outer else A.from_dict(out.get((),{}))),orders


def enclose_coefficients(one,zero,vals):
    def enc(P):
        if not P:return [zero]
        out=[zero]*(P.degree(0)+1)
        for (j,*es),c in P.items():
            assert len(es)==len(vals)
            t=one*int(c.numerator)/int(c.denominator)
            for v,e in zip(vals,es):
                if e:t*=v**e
            out[j]+=t
        return out
    return enc



def exact_cardinal_identity():
    R,t,q0,q1,q2,q3,h0,h1,h2,h3=ring("t,q0,q1,q2,q3,h0,h1,h2,h3",QQ)
    A=q0*q2-q1*q1
    B=2*q1*q2*q3-q0*q3*q3-q2**3
    o0,o1,o2=q2*q2-q1*q3,q0*q3-q1*q2,-A
    Om=o0+o1*t+o2*t*t
    H=h0+h1*t+h2*t*t+h3*t**3
    L=h1*q0+h2*(q1+t*q0)+h3*(q2+t*q1+t*t*q0)
    J=o2*(t*q0+q1)+o1*q0
    D=A*(h0*q1+h1*q2+h2*q3)-B*h3
    assert Om*L-D-J*H==(h0*q0+h1*q1+h2*q2+h3*q3)*(A*t-o1)
    assert not D.compose([(h0,o0),(h1,o1),(h2,o2),(h3,0)])
    assert not D.compose([(h0,0),(h1,o0),(h2,o1),(h3,o2)])
    assert o0*q0+o1*q1+o2*q2==o0*q1+o1*q2+o2*q3==0


def rank_project(role=(0,2)):
    A,a,*co=ring("a,r0,r1,r2,r3,r4,m0,m1,m2,m3,m4,m5,m6",QQ)
    P,X,G,D,S2,E,H,Gb,b,Q,Kn,Cn,J,M,px=affine(A,a,co[5:])
    T,d=role
    old=(A.one,a,b)
    mu=lambda p:J(p)-p
    Delta=lambda p:M((X-G(old[T]))*mu(p))
    f=mu(Kn);g=mu(f);mf=mu(X*Kn)
    Pmom=Q.exquo(X-G(old[d]))
    Qb=Q.exquo(X-G(b))
    M0,M1,MX=[M(Pmom*p)for p in (f,g,mf)]
    D0,D1,DX=map(Delta,(f,g,mf))
    NN=M0*D1-M1*D0
    YY=MX*D1-M1*DX
    RR=M0*DX-MX*D0
    N,vs=saturate(G(NN)+G(YY)*X+G(RR)*X*X)
    n,y,r=(N[i,]for i in range(3))
    assert vs==[0]*8 and [p.degree(a)for p in (n,y,r)]==[9 if d==0 else 8 if T else 7]*3
    assert all(n.evaluate(a,t) and r.evaluate(a,t) for t in (1,2,3))
    R=sum(G(rr)*X**i for i,rr in enumerate(co[:5]))
    Fsn=(a-1)**2*S2*E;cs=3*S2*D
    Fn=G(S2*E*R.evaluate(X,A.one))*Q.exquo(X-1)+G(2*E*R.evaluate(X,a))*Q.exquo(X-G(a))-G(D*R.evaluate(X,b))*Qb
    Un=(Kn*Fn-G(2*D*Fsn)*R).exquo(Q)
    Fn.exquo(G((a-1)**2))
    Un.exquo(G((a-1)**2))
    Bn=Cn*Un-2*G(H)*Fn
    p2,b2=px[2,],Bn[2,]
    lx=G(px[1,])+2*G(p2)*(X+1);lr=G(Bn[1,])+2*G(b2)*(X+1)
    ux1=-6*(a-1)*(2*a*a-10*a+11)
    hx=G(px[0,]+2*ux1)+G(4*E+ux1)*X
    hr=G(cs)*(Un+2*G(Un[1,]))
    kx=G(ux1)+px;kr=G(cs*Un[1,])+Bn
    ll=lx*G(b2)-lr*G(p2)
    lh=lx*kr+G(b2)*hx-lr*kx-G(p2)*hr
    hh=hx*kr-hr*kx
    assert [p.degree()for p in (ll,lh,hh)]==[0,2,3]
    # At the old poles, the two moment rows make C_n(y) and
    # c_s+r C_n,1 multiples of H. Certify the exact X-row
    # substitution at the corresponding rational formal centre.
    q=Cn[1,];m=-Cn[0,];R0=-cs
    assert H.gcd(q*cs)==A.one
    Py=px[0,]*q*q+px[1,]*m*q+px[2,]*m*m
    (R0*q*(px[1,]*q+p2*m)+4*E*m*q*q+px[0,]*q**3-(m+2*q)*Py).exquo(H)
    (R0*p2*q+ux1*q*q+Py).exquo(H)
    # First remove only shared guarded affine old factors.
    rows=ll+lh*X+hh*X**4
    rows,vs0=saturate(rows)
    assert vs0==[2,0,0,0,1,1,1,0]
    assert [[rows[j,].degree(a)for j in sl]for sl in ((0,),range(1,4),range(4,8))]==[[5],[6,6,5],[6,6,6,6]]
    B0=rows[0,];B1=[rows[j,]for j in range(1,4)];B2=[rows[j,]for j in range(4,8)]
    return B0,B1,B2,n,y,r

def zero_wedges(terminal_a=False,terminal_b=False):
    A,a,*co=ring("a,r0,r1,r2,r3,r4,m0,m1,m2,m3,m4,m5,m6",QQ)
    P,X,G,D,S2,E,H,_,b,Q,Kn,Cn,J,mean,px=affine(A,a,co[5:])
    rs=co[:5]
    fs=(a-1)**2*S2*E
    R=sum(G(r)*X**j for j,r in enumerate(rs))
    F=G(S2*E*R.evaluate(X,A.one))*Q.exquo(X-1)+G(2*E*R.evaluate(X,a))*Q.exquo(X-G(a))-G(D*R.evaluate(X,b))*Q.exquo(X-G(b))
    U=(Kn*F-G(2*D*fs)*R).exquo(Q)
    B=Cn*U-2*G(H)*F
    ex=Q.exquo(X-1),Q.exquo(X-G(a)),Q.exquo(X-G(b))
    old=(A.one,a,b)
    fn=J(Kn)-Kn
    E2=J(fn)-fn
    al0=J(X*Kn)-X*Kn
    rec_scale=D*H*(a-1)**2*S2
    result=[]
    for i,(Pi,x) in enumerate(zip(ex,old)):
        ri=R.evaluate(X,x)
        al=G(al0.evaluate(X,x))-G(fn.evaluate(X,x))*X
        be=E2.evaluate(X,x)
        Ag=B*al-G(rec_scale*ri)*px
        Bg=G(be)*B-G(rec_scale*ri)*(G(4*E)-px)
        m1=G(mean(Pi*al0))-G(mean(Pi*fn))*X
        m2=G(mean(Pi*E2))
        W=m1*Bg-m2*Ag
        if i==(2 if terminal_b else 1 if terminal_a else 0):
            W-=G(rec_scale*Pi.evaluate(X,x))*(G(be)*px-(G(4*E)-px)*al)
        W,orders=saturate(W)
        degs=[W[j,].degree(a)for j in range(W.degree()+1)]
        assert orders==[2,0,0,0,1,1,int(i==2),0]
        if terminal_b:
            assert degs==([15,14,14,14] if i==2 else [17 if i==1 else 14]*4)
            nd=[max(ex[0]+2*sum(ex[1:6])for ex in W[j,])for j in range(4)]
            assert nd==[19 if i==1 else 16]*4
        else:
            assert degs==([18,17,17,17] if terminal_a and i==1 else [17 if i==1 else 14]*4)
        result.append(W)
    return result


def exact_old_valuations(f,g):
    # Translation X=Y+4-a is unipotent in the padded quadratic
    # Bezout basis. Verify the needed jets before any enclosure.
    from itertools import permutations
    from math import comb
    P=f.ring; X=P.gens[0]; A=P.domain.ring; a=A.gens[0]; R=A.drop(a)
    f,g=[p.compose(X,X+P.ground_new(4-a)) for p in (f,g)]
    which=(((1,0),),((2,0),),((3,0),),((3,0),(2,1)),((3,1),),((3,2),))
    def Taylor(p,at,k):
        terms={}
        for (j,*es),v in p.items():
            if j>=k:
                es=tuple(es)
                terms[es]=terms.get(es,0)+v*comb(j,k)*at**(j-k)
        return R.from_dict(terms)
    for at,m,lower in ((1,18,(10,7,7,4,4,4)),(2,10,(6,4,4,2,2,2)),(3,5,(3,2,2,1,1,1))):
        F,G=[[[Taylor(p[i,],at,k)for k in range(max(lower))]for i in range(4)] for p in (f,g)]
        for ij,c in zip(which,lower):
            for k in range(c):
                assert sum((F[i][t]*G[j][k-t]-F[j][t]*G[i][k-t]
                            for i,j in ij for t in range(k+1)),R.zero)==0
        u,v,w,r,s,t=lower
        V=[[u,v,w],[v,r,s],[w,s,t]]
        assert min(sum(V[i][p[i]]for i in range(3))for p in permutations(range(3)))==m


def terminal_polynomial_enclosure(u,terminal_b=False):
    one,zero,scale,mul,add,M=(u[k]for k in ("one","zero","scale","mul","add","M"))
    R0,R1,R2=(u[k]for k in ("R0","R1","R2"))
    if terminal_b:
        vals=[[r0-r1+r2,2*r1-4*r2,4*r2]for r0,r1,r2 in zip(R0,R1,R2)]+[[M([zero]*i+[one])]for i in range(7)]
    else:
        vals=[list(t)for t in zip(R0,R1,R2)]+[[M([zero]*i+[one])]for i in range(7)]
    ppow=lambda x,k:([one] if k==0 else x if k==1 else mul(x,ppow(x,k-1)))
    def enc(P):
        out=[zero]
        for (j,*es),c in P.items():
            C=[one*int(c.numerator)/int(c.denominator)]
            for v,e in zip(vals,es):
                if e:C=mul(C,ppow(v,e))
            out=add(out,[zero]*j+C)
        return out
    return enc

def check_pencil_rank(u,data,Ball,role=(0,2)):
    (one,zero,sep,peval,margin,add,mul,scale,sub,quo,cover,tighten,M,RT,VT,mu)=(
        u[k]for k in ("one","zero","sep","peval","margin","add","mul","scale","sub","quo","cover","tighten","M","RT","VT","mu"))

    T,d=role
    R=RT(one)
    enc=terminal_polynomial_enclosure(u,terminal_b=T==2) if T else enclose_coefficients(one,zero,R+[M([zero]*j+[one])for j in range(7)])
    b0,b1,b2,N,Y,R0=rank_project(role)
    b0=enc(b0);b1=list(map(enc,b1));b2=list(map(enc,b2));N=enc(N);Y=enc(Y);R0=enc(R0)
    sep(N[-1]); covers=cover(N,90)
    pole_pow={(0,2):8,(0,1):-2,(1,0):-3,(2,0):9}.get(role)
    if pole_pow is None:assert not covers
    else:
        assert len(covers)==1
        a0=covers[0]
        a=tighten(N,a0)or a0
        assert max(margin(peval(v,a))for v in (Y,R0))>(Ball.unit<<pole_pow if pole_pow>=0 else Ball.unit>>(-pole_pow))
    Np=([one],N,mul(N,N),mul(N,mul(N,N)))
    Yp=([one],Y,mul(Y,Y),mul(Y,mul(Y,Y)))
    pp=add(mul(b0,mul(N,mul(R0,R0))),
           *(mul(b1[j],mul(R0,mul(Yp[j],Np[2-j])))for j in range(3)),
           *(mul(b2[j],mul(Yp[j],Np[3-j]))for j in range(4)))
    reduced_deg=23 if d==0 else 20 if T else 15
    assert len(pp)==reduced_deg+13
    sep(pp[-1])
    for old,n in ((1,6),(2,4),(3,2)):
        for _ in range(n):
            pp=quo(pp,[-old*one,one])
    assert len(pp)==reduced_deg+1
    aa=cover(pp,90)
    count,cut_pow={(0,2):(7,12),(0,1):(7,12),(1,2):(6,3),
                   (1,0):(11,6),(2,1):(6,8),(2,0):(9,6)}[role]
    assert len(aa)==count
    cuts=[]
    for a0 in aa:
        a=tighten(pp,a0)or a0
        for guard in old_guards(a)[:7]:sep(guard)
        nd=sep(peval(N,a))
        y,r=peval(Y,a)/nd,peval(R0,a)/nd
        old=(one,a,2*a-1)
        K,C,_,Q,model,_=data(u,old)
        f=mu(K)
        Ur,Br=model(RT(old[T]))
        cR=r*(Br[1]+2*(y+1)*Br[2])+peval(Ur,y+2)
        sR=r*Br[2]+Ur[1]+peval(Br,y)
        z=y+2-cR/sep(sR)
        q=[M([zero]*j+Q)for j in range(4)]
        O=[q[2]**2-q[1]*q[3],q[0]*q[3]-q[1]*q[2],q[1]**2-q[0]*q[2]]
        sy=peval(C,y)*peval(O,y); fy=peval(f,y);oz=peval(O,z)
        W=sy*peval(K,z)+fy*oz
        D=sy*peval(f,z)-fy*peval(C,z)*oz
        c=r*D-(z-y)*W
        cuts.append(margin(c))
    assert min(cuts)>Ball.unit//(1<<cut_pow)
    labels=("1","a","b")
    pole="no Cramer poles" if pole_pow is None else f"one Cramer pole cut >2^{pole_pow}"
    print(f"Affine terminal {labels[T]} / penultimate {labels[3-T-d]}: exact rank-three pencil; {pole}, degree {reduced_deg} / {count} scalar cuts >2^-{cut_pow}.")

def check_zero_tap(u,Ball,terminal_a=False,terminal_b=False):
    (one,zero,peval,sep,margin,add,mul,scale,sub,quo,cover,tighten,M,RT)=(
        u[k] for k in ("one","zero","peval","sep","margin","add","mul","scale","sub","quo","cover","tighten","M","RT"))
    vals=RT(one)+[M([zero]*j+[one])for j in range(7)]
    if terminal_b:
        enc=terminal_polynomial_enclosure(u,terminal_b=True)
        W=zero_wedges(terminal_b=True)
    else:
        enc=terminal_polynomial_enclosure(u) if terminal_a else enclose_coefficients(one,zero,vals)
        W=zero_wedges(terminal_a)
    exact_old_valuations(W[0],W[2])
    polys=[[enc(f[i,])for i in range(4)]for f in W]
    f,g=polys[0],polys[2]
    def c(i,j):return sub(mul(f[i],g[j]),mul(f[j],g[i]))
    U,V,W0,R0,S,T=c(1,0),c(2,0),c(3,0),add(c(3,0),c(2,1)),c(3,1),c(3,2)
    prod=lambda x,y,z:mul(x,mul(y,z))
    fp=add(prod(U,R0,T),scale(prod(V,W0,S),2*one),scale(prod(U,S,S),-one),
           scale(prod(V,V,T),-one),scale(prod(W0,W0,R0),-one))
    assert len(fp)==(97 if terminal_a or terminal_b else 85)
    sep(fp[-1])
    for a0,pow0 in ((1,18),(2,10),(3,5)):
        for _ in range(pow0):fp=quo(fp,[-a0*one,one])
    assert len(fp)==(64 if terminal_a or terminal_b else 52)
    sep(fp[-1]); aa=cover(fp,90)
    assert len(aa)==(37 if terminal_b else 29 if terminal_a else 27)
    counts=[0,0]
    cuts=[]
    for a0 in aa:
        a=tighten(fp,a0)or a0
        for g0 in old_guards(a)[:7]:
            sep(g0)
        cs=[[peval(c,a)for c in fs]for fs in polys]
        if terminal_a or terminal_b:
            idx=next(i for i,p in enumerate(cs) if margin(p[-1]))
            cc=cs[idx]
            for y0 in cover(cc,90):
                y=tighten(cc,y0)or y0
                cuts.append(max(margin(peval(p,y))for i,p in enumerate(cs)if i!=idx))
        else:
            cc=cs[0]
            sep(cc[-1])
            for y0 in cover(cc,90):
                y=tighten(cc,y0)or y0
                g_b,g_a=(peval(cs[i],y)for i in (2,1))
                if margin(g_b)>Ball.unit//(1<<17):
                    counts[0]+=1;cuts.append(margin(g_b))
                else:
                    counts[1]+=1;cuts.append(margin(g_a))
    if terminal_b:
        assert len(cuts)==111 and min(cuts)>Ball.unit//(1<<18)
        print("Affine terminal b: degree 63 / 37 old boxes / 111 first-clock zero-third cuts >2^-18.")
    elif terminal_a:
        assert len(cuts)==81 and min(cuts)>Ball.unit//(1<<17)
        print("Affine terminal a: degree 63 / 29 old boxes / 81 first-clock zero-third cuts >2^-17.")
    else:
        assert counts==[44,27] and min(cuts)>Ball.unit//(1<<17)
        print("Affine terminal 1, either old penultimate: degree 51 / 27 old boxes / 71 y lifts; old-b / old-a wedge cuts",counts,"> 2^-17.")



def main():
    args=tuple(argv[1:])
    legacy={('--graph',):(0,2),('--graph-b',):(0,1),('--zero-tap',):(0,2)}
    role=legacy[args] if args in legacy else OLD_ROLES[args]
    base=Path(__file__).resolve().parent
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<896
        provider=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
        provider["prepare"]()
        u=provider["prepare"].__globals__
        if args!=('--zero-tap',):
            exact_cardinal_identity()
            linked_data=run_path(str(base/"sdirk16-affine-masked-terminal-hankel.py"))["linked_data"]
            if role[0]:
                check_zero_tap(u,Ball,terminal_a=role[0]==1,terminal_b=role[0]==2)
            check_pencil_rank(u,linked_data,Ball,role)
        if not args or args==('--zero-tap',):check_zero_tap(u,Ball)
    finally:
        Ball.bits,Ball.unit=saved

if __name__=="__main__":main()
