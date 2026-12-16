#!/usr/bin/env python3
"""Affine zero-mask terminal 1: shared third comparators and zero-tap guard."""
from pathlib import Path
from runpy import run_path
from sys import argv
from sympy import QQ
from sympy.polys.rings import ring

assert __debug__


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


def graph_projectors():
    A,a,*ms=ring("a,m0,m1,m2,m3,m4,m5,m6",QQ)
    P,X,G,D,S2,E,H,Gb,b,Q,Kn,Cn,J,M,px=affine(A,a,ms)
    LL=Q.exquo(X-G(b)); xb=X-G(b)
    D1=lambda f:M((X-1)*(J(f)-f))
    basis=xb*Kn,X*xb*Kn,xb*Q
    L=list(map(lambda f:M(LL*f),basis))
    V=list(map(D1,basis))
    cc=[L[1]*V[2]-L[2]*V[1],L[2]*V[0]-L[0]*V[2],L[0]*V[1]-L[1]*V[0]]
    l0=2*H*cc[0]+Cn[0,]*cc[2];l1=2*H*cc[1]+Cn[1,]*cc[2]
    b0,o0=saturate(l0); b1,o1=saturate(l1)
    assert o0==o1==[0,0,0,0,1,1,0,0] and b0.degree(a)==b1.degree(a)==9
    l0,l1=b0,b1
    sl,o=saturate(l0+(4-a)*l1)
    q0=-8*a**3+12*a*a+11*a-15
    q1=12*a*a-26*a+10
    sr,or0=saturate((5-3*a)*l0*l0-q1*l0*l1+q0*l1*l1)
    assert sl.degree(a)==4 and o==[3,2,1,0,0,0,0,0]
    assert sr.degree(a)==21 and or0==[0]*8

    ux1=-6*(a-1)*(2*a*a-10*a+11)
    qq=G(5-3*a)*X*X+G(q1)*X+G(q0)
    r=-G(Gb)*(px+G(ux1))+G(3*S2*(3*a-5))*(X-G(b))
    assert Cn.evaluate(X,b)==-D*Gb and r.evaluate(X,4-a)==-2*H
    r=r-G(Gb)*qq
    assert r.degree()==1
    pp,os0=saturate((5-3*a)*r[0,]**2-q1*r[0,]*r[1,]+q0*r[1,]**2)
    assert pp.degree(a)==12 and os0==[0,0,0,1,0,0,0,0]
    return ((pp,r[0,],r[1,]),(sl,l0,l1),(sr,l0,l1))


def zero_wedges():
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
        if i==0:
            W-=G(rec_scale*Pi.evaluate(X,x))*(G(be)*px-(G(4*E)-px)*al)
        W,orders=saturate(W)
        degs=[W[j,].degree(a)for j in range(W.degree()+1)]
        assert orders==[2,0,0,0,1,1,int(i==2),0]
        assert degs==[17 if i==1 else 14]*4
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


def check_graph(u,linked_data,Ball):
    (one,zero,peval,sep,margin,add,cover,tighten,M,RT)=(
        u[k]for k in ("one","zero","peval","sep","margin","add","cover","tighten","M","RT"))
    vals=[M([zero]*j+[one])for j in range(7)]
    enc=enclose_coefficients(one,zero,vals)
    R=RT(one)
    total=[]
    for k,p in enumerate(graph_projectors()):
        ap,r0,r1=map(enc,p)
        sep(ap[-1]); bb=cover(ap,87)
        assert len(bb)==(8,2,9)[k]
        for bb0 in bb:
            a=tighten(ap,bb0)or bb0
            for d in old_guards(a)[:7]:
                sep(d)
            b=2*a-1
            y=4-a if k==1 else -peval(r0,a)/sep(peval(r1,a))
            z0=2*(a+1)-y
            K,C,_,Q,model,_=linked_data(u,(one,a,b))
            UR,BR=model(R)
            JX=[zero,zero]+[v/(i+2)for i,v in enumerate(K)]
            UX,BX=model(JX); PX=add([zero,one],BX)
            rho=-(UX[1]+peval(PX,y))/sep(PX[2])
            LR=BR[1]+2*(a+1)*BR[2]
            TR=peval(UR,z0)+(z0-y-2)*peval(BR,y)
            cR=rho*LR+TR
            total.append(margin(cR))
    assert len(total)==19 and min(total)>Ball.unit
    print("Affine T=1 / old a: 8+2+9 joint graph-slope guards >1.")

def check_zero_tap(u,Ball):
    (one,zero,peval,sep,margin,add,mul,scale,sub,quo,cover,tighten,M,RT)=(
        u[k] for k in ("one","zero","peval","sep","margin","add","mul","scale","sub","quo","cover","tighten","M","RT"))
    vals=RT(one)+[M([zero]*j+[one])for j in range(7)]
    enc=enclose_coefficients(one,zero,vals)
    W=zero_wedges()
    exact_old_valuations(W[0],W[2])
    polys=[[enc(f[i,])for i in range(4)]for f in W]
    f,g=polys[0],polys[2]
    def c(i,j):return sub(mul(f[i],g[j]),mul(f[j],g[i]))
    U,V,W0,R0,S,T=c(1,0),c(2,0),c(3,0),add(c(3,0),c(2,1)),c(3,1),c(3,2)
    prod=lambda x,y,z:mul(x,mul(y,z))
    fp=add(prod(U,R0,T),scale(prod(V,W0,S),2*one),scale(prod(U,S,S),-one),
           scale(prod(V,V,T),-one),scale(prod(W0,W0,R0),-one))
    assert len(fp)==85
    sep(fp[-1])
    for a0,pow0 in ((1,18),(2,10),(3,5)):
        for _ in range(pow0):fp=quo(fp,[-a0*one,one])
    assert len(fp)==52
    sep(fp[-1]); aa=cover(fp,90)
    assert len(aa)==27
    counts=[0,0]
    cuts=[]
    for a0 in aa:
        a=tighten(fp,a0)or a0
        for g0 in old_guards(a)[:7]:
            sep(g0)
        cs=[[peval(c,a)for c in fs]for fs in polys]
        cc=cs[0]
        sep(cc[-1])
        for y0 in cover(cc,90):
            y=tighten(cc,y0)or y0
            g_b,g_a=(peval(cs[i],y)for i in (2,1))
            if margin(g_b)>Ball.unit//(1<<17):
                counts[0]+=1;cuts.append(margin(g_b))
            else:
                counts[1]+=1;cuts.append(margin(g_a))
    assert counts==[44,27] and min(cuts)>Ball.unit//(1<<17)
    print("Affine terminal 1, either old penultimate: degree 51 / 27 old boxes / 71 y lifts; old-b / old-a wedge cuts",counts,"> 2^-17.")



def main():
    assert argv[1:] in ([],["--graph"],["--zero-tap"])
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
        if argv[1:]!=["--zero-tap"]:
            exact_cardinal_identity()
            linked_data=run_path(str(base/"sdirk16-affine-masked-terminal-hankel.py"))["linked_data"]
            check_graph(u,linked_data,Ball)
        if argv[1:]!=["--graph"]:
            check_zero_tap(u,Ball)
    finally:
        Ball.bits,Ball.unit=saved


if __name__=="__main__":main()
