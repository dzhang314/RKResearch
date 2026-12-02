#!/usr/bin/env python3
"""Literal old fifth prints and true five-row reverse prefix with two canceled shares."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import prod
from pathlib import Path
from flint import arb as A, ctx
from sympy import Poly, QQ, Rational as Q, cancel, jacobi, symbols

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-old"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b"
)
spec=spec_from_file_location("old",base/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)
ctx.dps=210
Z,O=A(0),A(1)
a=lambda v:A(str(v))
X=old.t

def nz(x):
    assert 0 not in x,x
    return x

def zero(v):
    assert 0 in v,v

def dot(x,y): return sum((a*b for a,b in zip(x,y)),Z)

def cut(l,r):
    return a((l+r)/2)+A(0,a((r-l)/2).upper())

def hull(s):
    p=[O]
    for v in s:
        q=[Z]*(len(p)+1)
        for i,x in enumerate(p):
            q[i]-=v*x
            q[i+1]+=x
        p=q
    return p

def sm(s,i):
    return s[:i]+s[i+1:]

def derh(s,i):
    return prod((s[i]-v for v in sm(s,i)),start=O)

def card(s):
    return [[v/nz(derh(s,i)) for v in hull(sm(s,i))] for i in range(len(s))]

def J(p,x):
    return sum((c*x**(i+1)/(i+1) for i,c in enumerate(p)),Z)

def matrix_solve(M,rhs):
    R=[list(x)+[y] for x,y in zip(M,rhs)]
    n=len(rhs)
    assert len(R)==n and all(len(r)==n+1 for r in R)
    for i in range(n):
        j=max(range(i,n),key=lambda k:abs(R[k][i]).lower())
        R[i],R[j]=R[j],R[i]
        q=nz(R[i][i])
        R[i]=[x/q for x in R[i]]
        for j in range(n):
            if j!=i:
                x=R[j][i]
                R[j]=[z-x*y for z,y in zip(R[j],R[i])]
    v=[r[-1] for r in R]
    for r,y in zip(M,rhs):zero(dot(r,v)-y)
    return v


def symbolic():
    Y,s,t,u=symbols("Y s t u")
    cs=lambda S:[prod((Y-x)/(y-x) for x in S if x!=y) for y in S]
    JX=lambda p,b:Poly(p,Y).integrate().eval(b)
    cf=lambda p,j:Poly(p,Y).nth(j)
    tar=[0,s,t,1,u]
    r=[JX(p,u) for p in cs(tar)]
    h1=s**3/6
    h2=cancel(h1*(1-s)/(t-1)*r[1]/r[2])
    h3=cancel(h1*(s-t)/(t-1)*r[1]/r[3])
    hg=[0,h1,h2,h3]
    a2=[JX(p,t)+h2*cf(p,2) for p in cs([0,s,t])]
    dot0=lambda a,b:sum(x*y for x,y in zip(a,b))
    d=(dot0(a2,[0,s**3,t**3])-t**4/4)/h2
    f=dot0(a2,hg)/h2
    phi=(1-s)/(t-s)
    K=cancel(3*s/2+phi*(d-3*s/2))
    R=cancel(s/2+phi*(f-s/2))
    a3=[cancel(JX(p,1)+h3*(cf(p,2)+K*cf(p,3))) for p in cs([0,s,t,1])]
    dt=(20*u-30)*s*t+(20*u-15*u*u)*(s+t)+12*u**3-15*u*u
    ans=(s*s*u*u*(s-1)*(t-1)*dt**2/
         (72*(s-u)**2*(t-u)*(10*s*t-5*s*u-5*t*u+3*u*u)**2*(5*s*u-10*s-3*u*u+5*u)))
    assert cancel(dot0(a3,hg)-R*h3-ans)==0
    print("Exact square factor for the true third physical mark, with a moving Möbius clock relation.")

def literal():
    symbolic()
    JJ=Poly(jacobi(6,1,1,2*X-1),X,domain=QQ)
    LL=JJ*Poly(X*(X-1),X,domain=QQ)
    assert all((LL*Poly(X**j,X,domain=QQ)).integrate().eval(1)==0 for j in range(6))
    iso=JJ.intervals(eps=Q(1,10**165))
    assert len(iso)==6 and all(0<l<r<1 and n==1 for (l,r),n in iso)
    a1,a2,a3,a4,a5,a6=[cut(l,r) for (l,r),n in iso]
    L=[Z,a1,a2,a3,a4,a5,a6,O]
    wL=[J(p,O) for p in card(L)]
    assert all(w>0 for w in wL)
    zero(wL[0]-O/56)
    for j in range(14):zero(dot(wL,[x**j for x in L])-O/(j+1))
    q,u=a6,a1/a6
    assert 0<u<1
    # Old a,v are the two middle actual Lobatto nodes.
    scale=1-a3
    ep=old.nine_and_copies()
    c0=[scale*a(x) for x in ep["c"][:9]]
    h=[scale**3*a(x) for x in ep["h"][:9]]+[Z]*3
    g=[scale**5*a(x) for x in ep["g"][:9]]+[Z]*3
    A0=[[scale*a(v) for v in row] for row in ep["rows"][:9]]
    pure=(0,7,9,10,11)
    pows=lambda x,j:[y**j for y in x]
    d=[x**3*y for x,y in zip(c0,h)]+[Z]*3
    zero(dot(A0[7],d))
    f7a=nz(dot(A0[7],pows(c0,7))-c0[7]**8/8)
    zero(f7a+scale**8*a(Q(17,88200)))
    C=f7a*derh(L,3)*wL[3]/(a3-1)
    sig7=[C*(x-1)/(wL[i]*nz(derh(L,i))) for i,x in enumerate(L)]
    zero(sig7[3]-f7a)
    features_at=lambda cs,d:[pows(cs,j) for j in range(d+1)]+[[x**j*y for x,y in zip(cs,h)] for j in range(3)]+[g]
    AA,BB,CC=20*u-30,20*u-15*u*u,12*u**3-15*u*u
    graph=lambda s:-(BB*s+CC)/nz(AA*s+BB)
    def data(s):
        tn=graph(s)
        c=c0+[1-q*s,1-q*tn,1-a4]
        row12=matrix_solve(features_at(c,7),
                           [c[11]**j/j for j in range(1,8)]+[c[11]**8/8+sig7[4]]+[Z]*4)
        return tn,c,row12,dot(row12,d)
    si=lambda z:1 if nz(z)>0 else -1
    l,r=Q(-3524,10000),Q(-3522,10000)
    signl,signr=si(data(a(l))[-1]),si(data(a(r))[-1])
    assert signl*signr==-1
    for _ in range(135):
        mid=(l+r)/2
        if si(data(a(mid))[-1])==signl:l=mid
        else:r=mid
    assert si(data(a(l))[-1])==signl and si(data(a(r))[-1])==signr
    s=cut(l,r)
    tn,c,row12,delta=data(s)
    zero(delta)
    zero(AA*s*tn+BB*(s+tn)+CC)
    ps,pt=q*s,q*tn
    assert ps<0<pt<a1 and r-l<Q(1,10**44)
    assert all(abs(x-y)>a(Q(7,1000)) for i,x in enumerate(c) for y in c[:i])
    features=lambda deg:features_at(c,deg)
    print("Exact guarded real old A_o d(v)=0 contact on the same literal third-mark curve.")
    # The two old carrier amplitudes give zero true A e at the last old live site.
    gs=nz(row12[10])/100
    gt=-nz(row12[9])/100
    e=[Z]*9+[gs,gt,Z]
    for i,x in enumerate((gs,gt),start=9):
        inds=list(range(9))+[i]
        rhs=[c[i]**j/j for j in range(1,7)]+[Z]*4
        rhs[5]+=x
        row=matrix_solve([[p[j] for j in inds] for p in features(5)],rhs)
        A0.append(row[:-1]+[Z]*(i-9)+row[-1:])
    A0.append(row12)
    assert all(len(row)==i+1 for i,row in enumerate(A0))
    for row,x in zip(A0,c):
        zero(sum(row,Z)-x)
    oldprint=lambda k:[dot(row,pows(c,k))-x**(k+1)/(k+1) for row,x in zip(A0,c)]
    rho5,rho6,rho7=map(oldprint,(5,6,7))
    for i in pure:
        zero(rho5[i]-e[i])
        if i not in (9,10):zero(rho6[i])
    zero(rho7[11]-sig7[4])
    zero(dot(row12,e))

    weights=[wL[-1],wL[3],a(Q(1,100)),a(Q(1,120)),wL[4]]
    Xnew=[Z,ps,pt,q,a1,a2,a5,q]
    w=[wL[0],-weights[2],-weights[3],wL[6]/3,wL[1],wL[2],wL[5],2*wL[6]/3]
    assert all(0 not in x for x in weights+w)
    zero(w[1]+weights[2]);zero(w[2]+weights[3]);zero(w[3]+w[7]-wL[6])
    k5=[Z,gs,gt,Z,Z,Z,Z,Z]
    k6=[Z,rho6[9],rho6[10],Z,Z,Z,Z,Z]
    k7=[sig7[0],rho7[9],rho7[10],sig7[6],sig7[1],sig7[2],sig7[5],sig7[6]]
    xs=[1-c[i] for i in pure]+Xnew
    ww=weights+w
    for j in range(14):
        zero(dot(ww,pows(xs,j))-O/(j+1))
    for j,k,pp in ((8,k5,rho5),(7,k6,rho6),(6,k7,rho7)):
        vv=[pp[i] for i in pure]+k
        for b in range(j):
            zero(dot(ww,[x**b*y for x,y in zip(xs,vv)]))
    f5=[rho5[i] for i in pure]+k5
    f6=[rho6[i] for i in pure]+k6
    for j in range(2):
        zero(dot(ww,[x**j*y*y for x,y in zip(xs,f5)]))
    zero(dot(ww,[x*y for x,y in zip(f5,f6)]))
    print("Actual 8-point Lobatto attachment with two zero-pooled old/new shares and a live repeated off label.")
    print("Exact complete fifth, sixth, seventh print moments, square and fifth-times-sixth moment paid.")

    # Normalized to q=1 for the off P4 cardinal row and its two actual annihilators.
    Y=[Z,s,tn,O,u]
    Au=[J(p,u) for p in card(Y)]
    h1=s**3/6
    h2=h1*(1-s)/nz(tn-1)*nz(Au[1])/nz(Au[2])
    h3=h1*(s-tn)/nz(tn-1)*nz(Au[1])/nz(Au[3])
    hY=[Z,h1,nz(h2),nz(h3),Z]
    As=[s/2,s/2]
    At=[J(p,tn)+h2*p[2] for p in card(Y[:3])]
    k3=3*s/2+(1-s)/nz(tn-s)*((dot(At,pows(Y,3))-tn**4/4)/h2-3*s/2)
    R=s/2+(1-s)/nz(tn-s)*(dot(At,hY)/h2-s/2)
    Aq=[J(p,O)+h3*(p[2]+k3*p[3]) for p in card(Y[:4])]
    zero(dot(Aq,hY)-R*h3)
    zero(dot(Au,hY))
    zero(dot(Au,[x*y for x,y in zip(Y,hY)]))
    Ahat=[[q*x for x in row] for row in ([Z],As,At,Aq,Au)]
    Hh=[v*q**3 for v in hY]
    D3=[Z]+[dot(Ahat[i],pows(Xnew,3))-Xnew[i]**4/4 for i in range(1,4)]+[Z]
    S=[dot(row,Hh) for row in Ahat]
    for p in range(5):zero(dot(Ahat[4],pows(Xnew,p))-a1**(p+1)/(p+1))
    for i,row in enumerate(Ahat):
        assert len(row)==i+1
        for j in range(3):
            zero(dot(row,pows(Xnew,j))-Xnew[i]**(j+1)/(j+1)-(Hh[i] if j==2 else Z))
    for v0 in (Hh,[x*y for x,y in zip(Xnew,Hh)],D3,S):
        zero(dot(Ahat[4],v0))
    print("Five literal reverse rows: third actual marked action, first P4 off row and all four actual annihilations.")

    zero(dot(row12,d))
    @lru_cache(None)
    def ph(T):
        vv=[[dot(row,ph(B)) for row in A0] for B in T]
        return [prod((z[i] for z in vv),start=O) for i in range(12)]
    count=0
    for m in range(1,8):
        for T in old.trees(m):
            va=ph(T)
            for i in pure:
                q0=c[i]**(m-1)/(old.den(T)//m)
                if m==7 and len(T)==1:
                    q0+=e[i]/(old.den(T[0])//6)
                zero(va[i]-q0)
                count+=1
    assert count==425
    print("All 425 literal old measured profiles through seven; both true old active unary contacts paid.")
    return locals()


if __name__=="__main__":
    literal()
