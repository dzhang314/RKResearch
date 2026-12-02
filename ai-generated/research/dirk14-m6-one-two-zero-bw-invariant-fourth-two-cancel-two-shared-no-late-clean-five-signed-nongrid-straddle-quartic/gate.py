#!/usr/bin/env python3
"""No-outside straddle: exact quartic and actual normalized unit guards.
Uses only manifest-pinned definitions from the preceding paired contact.
"""
from ast import parse,Module,For
from pathlib import Path
from hashlib import sha256
from itertools import permutations,combinations
from math import prod
from os import environ,pathsep
from sys import argv
from types import ModuleType
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
name,digest=(here/"PINNED.tsv").read_text().splitlines()[1].split("\t")
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
src=parent/"gate.py"
m=parse(src.read_text(),filename=str(src))
assert isinstance(m.body[-1],For) and not any(isinstance(n,For) for n in m.body[:-1])
B=ModuleType("paid_pair")
B.__file__=str(src)
exec(compile(Module(body=m.body[:-1],type_ignores=m.type_ignores),str(src),"exec"),B.__dict__)
A,E,RR,M=B.A,B.E,B.RR,B.M
assert B.direct==direct==A.direct

def coeffs(K,R,ts,ys):
    n=len(ts)
    G=[[t**i for i in range(n)]+[v] for t,v in zip(ts,ys)]
    for j in range(n):
        i=next(i for i in range(j,n) if G[i][j]!=K(0))
        G[i],G[j]=G[j],G[i]
        k=G[j][j].inverse()
        G[j]=[k*v for v in G[j]]
        for i in range(n):
            if i==j:continue
            k=G[i][j]
            G[i]=[x-k*y for x,y in zip(G[i],G[j])]
    assert all(G[i][j]==K(int(i==j)) for i in range(n) for j in range(n))
    return R([row[-1] for row in G])

def early(K,R,ts,ds):
    x,G,(H,K1,K2),(L4,L5,L6)=M.measured(K,R,ts,ds)
    g=A.row(K,ts,(K(0),K(1),L4,L5))
    G2=K2-x*K1-sum(t*(t-x)*d*u for d,t,u in zip(ds,ts,g))
    P4=prod(x-t for t in ts)
    def integral(q):
        return R([K(0)]+[q[i]/K(i+1) for i in range(q.degree()+1)])
    if direct:
        R0=coeffs(K,R,ts,tuple(d/t for t,d in zip(ts,ds)))
        R1=coeffs(K,R,ts,ds)
        S1,S2=R0[3],R1[3]
        Iq=integral(x*P4)
        J=coeffs(K,R,ts,tuple(-Iq(t)/d for t,d in zip(ts,ds)))
    else:
        e1,e2,e3=(sum(prod(v) for v in combinations(ts,k)) for k in (1,2,3))
        J=L6-e1*L5+e2*L4-e3
        S1=B.leading(K,ts,tuple(d/t for t,d in zip(ts,ds)))
        S2=B.leading(K,ts,ds)
        R0=A.interp(ts,tuple(d/t for t,d in zip(ts,ds)),x)
    V=G2-(S2-x*S1)*J
    C1=G-S1*J
    assert V.degree()<=4 and G.degree()<=3
    return x,G,V,J,C1,P4,R0,S1,(H,K1,K2),(L4,L5,L6)

def qrem(K,R,f,g):
    if not direct:
        return divmod(f,g)
    v=g[g.degree()].inverse()
    a=list(f.a)
    b=[K(0)]*max(0,f.degree()-g.degree()+1)
    while a and len(a)>=len(g.a):
        k=len(a)-len(g.a)
        u=a[-1]*v
        if u:
            for j,w in enumerate(g.a):a[k+j]-=u*w
        assert not a[-1]
        b[k]=u
        a.pop()
    return R(b),R(a)

def quartic(K,R,ts,ds,s,data):
    x,G,V,J,C1,P4,U0,S1,Ks,Ls=data
    H,K1,K2=Ks; L4,L5,L6=Ls
    q5=x*P4
    def integral(q):return R([K(0)]+[q[i]/K(i+1) for i in range(q.degree()+1)])
    if direct:
        U1=coeffs(K,R,ts,ds)
        E=x*U0
        M0=integral(E)
        st=integral(x*U1)
        V0=U0[1]+U0[2]*L4+S1*L5
        A2=G+x*(H-V0)
    else:
        g=A.row(K,ts,(K(0),K(1),L4,L5))
        m=A.row(K,ts,tuple(x**(k+1)*(K(1)/K(k+1)) for k in range(1,5)))
        e=A.row(K,ts,tuple(x**k for k in range(1,5)))
        E=sum(d*u for d,u in zip(ds,e))
        M0=sum(d*u for d,u in zip(ds,m))
        st=sum(t*d*u for d,t,u in zip(ds,ts,m))
        V0=sum(d*u for d,u in zip(ds,g))
        A2=K1-sum(t*d*u for d,t,u in zip(ds,ts,g))
    hp=H-V0
    assert hp.degree()<=2 and A2.degree()<=2 and E[4]==S1
    B0,e=qrem(K,R,E*hp-M0,q5)
    B2,f=qrem(K,R,st-E*A2,q5)
    assert e==f==R(0) and B0.degree()<=1 and B2.degree()<=1
    assert B0[1]==S1*hp[2] and B2[1]==-S1*A2[2]
    const=(s*s/2,s**3/3,s**4/4,s**5/5,s**6/6)
    slope=(K(0),K(1),L4(s),L5(s),L6(s))
    if direct:
        T0,T1=A.row(K,ts+(s,),const),A.row(K,ts+(s,),slope)
        W=tuple(R([sum(d*t**j*u for d,t,u in zip(ds,ts,T0)),
                   sum(d*t**j*u for d,t,u in zip(ds,ts,T1))+s**j*T0[-1]-P(s),
                   s**j*T1[-1]]) for j,P in enumerate(Ks))
    else:
        T=A.row(K,ts+(s,),tuple(a+b*x for a,b in zip(const,slope)))
        W=tuple(sum(d*t**j*u for d,t,u in zip(ds,ts,T))+x*s**j*T[-1]-x*P(s)
                for j,P in enumerate(Ks))
    W0,W1,W2=W
    rr=W1-s*W0; ss=W2-s*W1
    assert rr.degree()<=1 and ss.degree()<=1
    ch=(x*(K(1)/s)-U0(s))*(K(1)/P4(s))
    a=S1*W1-ch*ss
    b=ch*rr-S1*W0
    U,V=(ss*B0[i]+rr*B2[i] for i in range(2))
    c=ss*U+S1*rr*(ss*hp[0]-rr*A2[0])
    d=ss*V-rr*U+S1*rr*(ss*hp[1]-rr*A2[1])
    top=-rr*V+S1*rr*(ss*hp[2]-rr*A2[2])
    assert top==R(0) and all(f.degree()<=2 for f in (a,b,c,d))
    Pi=b*c-a*d
    Q=ss*b+rr*a
    n=-a
    q6=n*prod(n-t*b for t in ts+(s,))
    return a,b,Pi,Q,q6
def det(K,R,S,T,m,n):
    assert S.degree()==m and 0<=T.degree()<=n
    if not direct:assert S.gcd(T).degree()==0
    else:assert S[m].inverse()*S[m]==K(1)
    fac=S[m]**(n-T.degree())
    f,g=S,T
    while g.degree()>0:
        i,j=f.degree(),g.degree()
        if direct:
            mod=RR.M
            sm=RR.gcd(g[j].a,mod)
            if sm!=(1,):
                other,r=RR.quotrem(mod,sm)
                assert not r and RR.gcd(sm,other)==(1,)
                assert 1<len(sm)<len(mod) and 1<len(other)<len(mod)
                sc=tuple(w.a for w in S.a)
                tc=tuple(w.a for w in T.a)
                RR.init(E,A.p,sm)
                v1=det(K,R,R([K(u) for u in sc]),R([K(u) for u in tc]),m,n).a
                u1=K(other).inverse().a
                RR.init(E,A.p,other)
                v2=det(K,R,R([K(u) for u in sc]),R([K(u) for u in tc]),m,n).a
                u2=K(sm).inverse().a
                RR.init(E,A.p,mod)
                return K(E.add(E.mul(E.mul(v1,u1),other),E.mul(E.mul(v2,u2),sm)))
            _,h=qrem(K,R,f,g)
        else:h=f%g
        if h==R(0):return K(0)
        fac=fac*((-1)**(i*j))*g[j]**(i-h.degree())
        f,g=g,h
    assert g.degree()==0
    return fac*g[0]**f.degree()

for p in (202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p;RR.init(E,p,(0,1))
    n=0;norms=[1]*7
    for a,b,c,r in permutations(labels,4):
        comp,u,v=M.opening_complement(a,b,c,r)
        for K,R,ts,ds,deg in M.openings(a,b,c,r,comp):
            data=early(K,R,ts,ds)
            S1=data[7]
            if direct:assert S1.inverse()*S1==1
            assert S1!=K(0)
            for s in labels:
                if s in (a,b,c,r):continue
                a0,b0,Pi,Q,q6=quartic(K,R,ts,ds,K(s),data)
                assert a0.degree()==b0.degree()==2 and Pi.degree()==4
                vals=(S1,det(K,R,a0,b0,2,2),Pi[4],Pi[0],det(K,R,Pi,b0,4,2),
                      det(K,R,Pi,Q,4,3),det(K,R,Pi,q6,4,12))
                assert all(v!=K(0) for v in vals)
                norms=[a*A.norm(b,deg)%p for a,b in zip(norms,vals)]
                n+=deg
    assert n==2160 and all(norms)
    print(p,"2160 algebraic contacts; signed no-outside quartic guard norm products",*norms)
