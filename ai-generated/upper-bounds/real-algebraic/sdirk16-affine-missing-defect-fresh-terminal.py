#!/usr/bin/env python3
"""Exact affine missing-defect exclusions; default fresh terminal or --old-terminal."""
assert __debug__
from pathlib import Path
from runpy import run_path
from sys import argv
from sympy import Poly, QQ, cancel, div, expand, integrate, interpolate, invert, prod, symbols

a,X,Y,Z=symbols("a X Y Z")
b=2*a-1
e=Poly(4*a**3-24*a*a+39*a-17,a,domain=QQ)
assert e.is_irreducible
Dold=a**3-7*a*a+10*a-2
S2=a*a-4*a+2
H0=(a-3)*(a-2)**2*(a-1)**3
J=lambda P:integrate(P,X)


def rem(v):
    n,d=cancel(v).as_numer_denom()
    n=Poly(n,a,domain=QQ).rem(e)
    d=Poly(d,a,domain=QQ).rem(e)
    return (n*invert(d,e)).rem(e).as_expr()


def reduced(P,*axes):
    return sum(rem(c)*prod(ax**i for ax,i in zip(axes,ij)) for ij,c in Poly(P,*axes).terms())


K=-1+2*X-X*X/2-(3*a-5)*(X-1)*(X-a)/Dold
p=Poly(K,X)
j=2*p.nth(2)/3-1
C=1+p.nth(1)+j+j*(X-1)/(2*K.subs(X,a))+2*p.nth(2)*X/3
gamma=rem(H0/(3*S2*Dold**2))
assert all(rem(v)!=0 for v in (Dold,S2,a-1,K.subs(X,1),K.subs(X,a),gamma))
K,C=reduced(K,X),reduced(C,X)
f=reduced(J(K)-K,X)
Q2=(X-1)*(X-a)
Q=(X-b)*Q2
K1=reduced(div(K,X-b,X)[0],X)
f2=reduced(div(f,X-b,X)[0],X)
assert reduced(K-(X-b)*K1,X)==0 and reduced(f-(X-b)*f2,X)==0
assert reduced(f2+C*K1-gamma*Q2,X)==0
eta=rem(J(Q).subs(X,b))
nu=Z-Y-2
dd=lambda P:cancel((P.subs(X,Z)-P.subs(X,Y))/(Z-Y))
banks=[]
for k in range(5):
    r=rem(b**k)
    P=reduced(r*J(Q)-eta*X**k,X)
    assert rem(P.subs(X,b))==0
    F=reduced(interpolate([(i,rem(P.subs(X,i)/K.subs(X,i))) for i in (1,a)],X),X)
    U,remainder=div(K*F-P,Q,X)
    assert reduced(remainder,X)==0
    U=reduced(U,X)
    B=reduced((r+U)*C/gamma-F,X)
    L=dd(B)
    V=(r*(C.subs(X,Y)+1)+U.subs(X,Z))/gamma
    H=reduced(nu*(f2.subs(X,Y)*L-dd(f2)*B.subs(X,Y))
              -K1.subs(X,Z)*L-dd(f2)*V,Y,Z)
    HP=Poly(H,Y,Z)
    assert HP.degree(Y)<=2 and HP.degree(Z)<=2 and HP.total_degree()<=3
    assert expand(HP.coeff_monomial(Y*Y*Z)+HP.coeff_monomial(Y*Z*Z))==0
    banks.append(H)
# Independent commutator degree and reciprocal-centre checks, before
# specializing the old scale, coefficients, or the sealed moments.
c0,c1,k0,k1,w0,w1,w2,g=symbols("c0 c1 k0 k1 w0 w1 w2 g")
CC=c0+c1*X
KK=k0+k1*X
FF=g*Q2-CC*KK
Om=w0+w1*X+w2*X*X
EZ0=(CC*Om).subs(X,Y)*((X-b)*(-KK+nu*FF)).subs(X,Z) \
    +(Y-b)*Om.subs(X,Z)*(-(1+nu*CC.subs(X,Z))*FF.subs(X,Y)+g*Q2.subs(X,Z))
Echeck,rr=div(expand(EZ0),Z-Y,Z)
assert rr==0
EP=Poly(Echeck,Y,Z)
assert EP.degree(Y)<=3 and EP.degree(Z)<=3 and EP.total_degree()<=5
assert expand(EP.coeff_monomial(Y**3*Z**2)+EP.coeff_monomial(Y**2*Z**3))==0
print("Exact missing-defect model bank and double reciprocal projection order checked.",flush=True)

provider=Path(__file__).resolve().with_name("sdirk16-affine-linked-terminal-one-old-a-exclusion.py")
u,_,Ball,linked=run_path(str(provider))["setup"](3584)
one,zero,sep,margin,cover,tighten,peval,hull,M,mu,add,mul,sub,scale,xap,xmul,quo=(
    u[k] for k in ("one","zero","sep","margin","cover","tighten","peval","hull","M","mu",
                  "add","mul","sub","scale","xap","xmul","quo"))


def num(P,A):
    return peval([int(v.p)*one/int(v.q) for v in reversed(Poly(P,a,domain=QQ).all_coeffs())],A)


def encode(P,A,x=X):
    P=Poly(P,x)
    return [num(P.nth(i),A) for i in range(max(0,P.degree())+1)]


def nested(P,A):
    return [encode(Poly(P,Z).nth(i),A,Y) for i in range(3)]


def roots(P,bits):
    sep(P[-1])
    return [tighten(P,V) or V for V in cover(P,bits)]


def syl(A,B):
    p,q=len(A)-1,len(B)-1
    return linked["numeric_det"]([[zero]*i+F[::-1]+[zero]*(n-i-1)
                                 for F,n in ((A,q),(B,p)) for i in range(n)])


def interpolate_interval(deg,fn):
    x0=-255*one/64
    h=one/4
    dif=[fn(x0+j*h) for j in range(deg+1)]
    S=[zero]
    P=[one]
    for j in range(deg+1):
        S=add(S,scale(P,dif[0]))
        if j<deg:
            dif=[(v-w)/(j+1) for w,v in zip(dif,dif[1:])]
            P=mul(P,[-(x0+j*h)/h,one/h])
    return S


def ev(A,Y):
    return [peval(c,Y) for c in A]


def literal(P):
    return [[c] for c in P]


def scale_nested(P,c):
    return [scale(v,c) for v in P]


def compact(P,degree,total):
    for i,Zi in enumerate(P):
        cap=min(degree,total-i)+1
        assert all(t.contains0() for t in Zi[cap:])
        P[i]=Zi[:cap]
    return P


def frame(A):
    b0=2*A-one
    old=[one,A,b0]
    k,c,f0,f20=(encode(P,A) for P in (K,C,f,f2))
    g=sep(num(gamma,A))
    Q2=hull(old[:2])
    Q=mul(Q2,[-b0,one])
    q0,q1,q2,q3=[M([zero]*i+Q) for i in range(4)]
    O=[q2*q2-q1*q3,q0*q3-q1*q2,q1*q1-q0*q2]
    d=[[q2,-q1],[-q1,q0]]
    n=[[q3,-q2],[-q2,q1]]
    nu=[[-2*one,-one],[one]]
    E0=xap(literal(scale(k,-1)),xmul(nu,literal(f0)))
    E1=xap(literal(scale(Q2,g)),
            scale_nested(xmul(xap([[one]],xmul(nu,literal(c))),[f20]),-1))
    raw=xap(xmul([mul(c,O)],E0),xmul([[-b0,one]],xmul(literal(O),E1)))
    E=[None]*(len(raw)-1)
    E[-1]=raw[-1]
    for j in range(len(E)-1,0,-1):
        E[j-1]=add(raw[j],mul([zero,one],E[j]))
    assert all(v.contains0() for v in add(raw[0],mul([zero,one],E[0])))
    assert len(E)==4
    E=compact(E,3,5)

    bank=[nested(P,A) for P in banks]
    return old,k,c,f0,g,Q,Q2,(q0,q1,q2,q3),O,d,n,E,bank


def audit_fresh(A):
    old,k,c,f0,g,Q,_,q,O,d,n,E,bank=frame(A)
    q0,q1,q2,q3=q
    sep(O[-1]);sep(O[1]*O[1]-4*O[0]*O[2])
    sep(syl(O,[q1,-q0]))
    sep(syl(O,[q2,-2*q1,q0]))
    H=[[zero]]
    for coeff,graph in zip((u["R0"],u["R1"],u["R2"]),(xmul(d,d),xmul(d,n),xmul(n,n))):
        F=[[zero]]
        for r,P in zip(coeff,bank):
            F=xap(F,scale_nested(P,r))
        H=xap(H,xmul(F,graph))
    assert len(H)==5
    H=compact(H,4,7)
    R=interpolate_interval(24,lambda x:syl(ev(H,x),ev(E,x)))
    assert all(v.contains0() for v in R[23:])
    R=R[:23]
    sep(R[-1])
    for _ in range(2):
        R=quo(R,O)
    assert len(R)==19
    ys=roots(R,150)
    matches=0
    margins=[2**25*Ball.unit]*3
    for y0 in ys:
        P,S=ev(H,y0),ev(E,y0)
        if margin(P[-1])<margin(S[-1]):
            P,S=S,P
        for z0 in roots(P,132):
            if not peval(S,z0).contains0():
                continue
            matches+=1
            T=peval(ev(n,y0),z0)/sep(peval(ev(d,y0),z0))
            B=[q2-T*q1,T*q0-q1]
            L=[-(q3-T*q2),B[0]]
            for i,tau in enumerate(old):
                Ft=add(L,scale(B,tau))
                if i==2:
                    F=mul(Q,Ft)
                else:
                    Qt=hull(old[:i]+old[i+1:])
                    cy=peval(c,y0)
                    nt=cy*(k[1]+k[2]*(y0+tau))-g*peval(Qt,y0)
                    F=add(scale(mul(Q,Ft),nt),
                          scale(mul(Qt,add(Ft,mul([y0,-one],B))),peval(k,tau)*cy))
                cut=M(mul([-T,one],mu(F)))
                margins[i]=min(margins[i],margin(cut))
    assert matches==len(ys)
    assert all(v>Ball.unit//(1<<13) for v in margins)
    return len(ys),matches


def audit_old(A):
    old,k,c,f0,_,_,Q2,_,_,d,n,E,bank=frame(A)
    models=[[zero]*j+[-old[2],one] for j in range(4)]
    ks=[sep(peval(k,i)) for i in old[:2]]
    old_diff=sep(A-one)
    corr=[]
    for G in models:
        f1,fa=[peval(G,i)/ki for i,ki in zip(old[:2],ks)]
        l=(fa-f1)/old_diff
        corr.append([f1-l,l])
    counts=[]
    for j,T in enumerate(old):
        H=[[zero]]
        for r,P in zip(u["RT"](T),bank):
            H=xap(H,scale_nested(P,r))
        assert len(H)==3
        H=compact(H,2,3)
        R=interpolate_interval(12,lambda xx:syl(ev(H,xx),ev(E,xx)))
        assert all(v.contains0() for v in R[11:])
        ys=roots(R[:11],155)
        matches=second=cuts=0
        moment_row=[M(mul([-T,one],mu(G))) for G in models]+[zero]
        for y0 in ys:
            P,S=ev(H,y0),ev(E,y0)
            if margin(P[-1])<margin(S[-1]):
                P,S=S,P
            zs=roots(P,138)
            second+=len(zs)
            for z0 in zs:
                if not peval(S,z0).contains0():
                    continue
                matches+=1
                W=peval(ev(n,y0),z0)/sep(peval(ev(d,y0),z0))
                x=old+[y0,z0,W]
                Ds=[M(hull(x[:i]+x[i+1:])) for i in range(6)]
                cy=peval(c,y0)
                w0=Ds[3]*peval(f0,y0)
                rows=[]
                for i,xx in enumerate(x):
                    left=cy*Ds[i]
                    rows.append([left*peval(G,xx)+w0*peval(F,xx)
                                 for G,F in zip(models,corr)]+[peval(Q2,xx)])
                for t in (0,1,2,5):
                    if t==j:
                        continue
                    A0=[rows[i] for i in range(6) if i not in (t,j)]+[moment_row]
                    assert margin(linked["numeric_det"](A0))>Ball.unit//(1<<35)
                    cuts+=1
        counts.append((len(ys),second,matches,cuts))
    return counts


old=roots([-17*one,39*one,-24*one,4*one],180)
assert len(old)==3
mode=argv[1:]
assert mode in ([],["--old-terminal"],["--both"])
if mode!=["--old-terminal"]:
    counts=[audit_fresh(A) for A in old]
    assert counts==[(14,14),(18,18),(14,14)]
    print("Three missing-defect old boxes, degree18: 14+18+14 complete first/second lifts;",
          "each of three old penultimates fails (138 cuts >2^-13).",flush=True)
if mode:
    counts=[audit_old(A) for A in old]
    assert counts==[[(10,20,10,30),(10,20,10,30),(8,16,8,24)],
                    [(8,16,8,24),(8,16,8,24),(8,16,8,24)],
                    [(10,20,10,30),(10,20,10,30),(10,20,10,30)]]
    print("Old terminal on three missing-defect boxes, degree10: 82 first, 164 second,",
          "82 matched (246 endpoint determinants >2^-35).",flush=True)
