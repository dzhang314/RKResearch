#!/usr/bin/env python3
"""One outside without any sixth-tap hypothesis: two true independent padded gates.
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

def packed(K,R,l,r):
    if not direct:return l*r
    l,r=R(l),R(r)
    if not l or not r:return R(0)
    d=len(RR.M)-1
    stride=2*d-1
    bits=((A.p-1)**2*min(len(l.a),len(r.a))*d).bit_length()
    mask=(1<<bits)-1
    def enc(q):
        return sum(c<<(bits*(stride*i+j))
                   for i,b in enumerate(q.a) for j,c in enumerate(b.a))
    val=enc(l)*enc(r)
    vals=[]
    for _ in range(len(l.a)+len(r.a)-1):
        c=[]
        for j in range(stride):
            c.append((val&mask)%A.p)
            val>>=bits
        vals.append(K(c))
    assert val==0
    return R(vals)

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

def at_first(K,R,ts,ds,data):
    x,G,V,J,C1,P4,U0,S1,Ks,Ls=data
    H,K1,K2=Ks; L4,L5,L6=Ls
    q5=x*P4
    def ip(f):return R([K(0)]+[f[i]/K(i+1) for i in range(f.degree()+1)])
    vp=[V**i for i in range(7)]; gp=[G**i for i in range(7)]
    def hom(f,n):
        assert f.degree()<=n
        if not direct:return sum(f[i]*vp[i]*gp[n-i] for i in range(f.degree()+1))
        w=R(0)
        for i in range(n,-1,-1):w=w*V+f[i]*gp[n-i]
        return w
    if direct:
        U1=coeffs(K,R,ts,ds)
        E0=x*U0
        M0=ip(E0);M1=ip(x*U1)-x*M0
        V0=U0[1]+U0[2]*L4+U0[3]*L5
    else:
        g=A.row(K,ts,(K(0),K(1),L4,L5))
        m=A.row(K,ts,tuple(x**(k+1)*(K(1)/K(k+1)) for k in range(1,5)))
        e=A.row(K,ts,tuple(x**k for k in range(1,5)))
        E0=sum(d*u for d,u in zip(ds,e))
        M0=sum(d*u for d,u in zip(ds,m))
        M1=sum((t-x)*d*u for t,d,u in zip(ts,ds,m))
        V0=sum(d*u for d,u in zip(ds,g))
    a=J*(V-x*G)
    d=a*hom(E0,4)+hom(q5,5)*C1
    T=C1*(a*G*hom(M1,6)-d*hom(G,3)) + S1*a*(d*hom(H-V0,2)-a*G*hom(M0,5))
    assert T.degree()<=38
    return T

def at_fifth(K,R,ts,ds,s,data):
    x,G,V,J,C1,P4,U0,S1,Ks,Ls=data
    H,K1,K2=Ks; L4,L5,L6=Ls
    const=(s*s/2,s**3/3,s**4/4,s**5/5,s**6/6)
    slope=(K(0),K(1),L4(s),L5(s),L6(s))
    if direct:
        T0,T1=A.row(K,ts+(s,),const),A.row(K,ts+(s,),slope)
        W=tuple((sum(d*t**j*u for d,t,u in zip(ds,ts,T0)),
                 sum(d*t**j*u for d,t,u in zip(ds,ts,T1))+s**j*T0[-1]-P(s),
                 s**j*T1[-1]) for j,P in enumerate(Ks))
    else:
        T=A.row(K,ts+(s,),tuple(a+b*x for a,b in zip(const,slope)))
        Ws=tuple(sum(d*t**j*u for d,t,u in zip(ds,ts,T))+x*s**j*T[-1]-x*P(s)
                 for j,P in enumerate(Ks))
        assert all(w.degree()<=2 for w in Ws)
        W=tuple(tuple(w[i] for i in range(3)) for w in Ws)
    f0,f1,f2=(P4*(v-x*u) for u,v in zip(W[0],W[1]))
    g0,g1,g2=(P4*(v-x*u) for u,v in zip(W[1],W[2]))
    f1+=(s-x)*J*U0(s)+P4(s)*C1
    f2-=(s-x)*J*(K(1)/s)
    g1+=P4(s)*(V-s*J*S1)+s*(s-x)*J*U0(s)
    g2-=(s-x)*J
    assert all(f.degree()<=5 for f in (f0,f1,f2,g0,g1,g2))
    if direct:
        P=(f2*g0-f0*g2)**2-(f2*g1-f1*g2)*(f1*g0-f0*g1)
    else:
        A0=((f2,f1,f0,R(0)),(R(0),f2,f1,f0),(g2,g1,g0,R(0)),(R(0),g2,g1,g0))
        P=sum((-1)**sum(v[i]>v[j] for i in range(4) for j in range(i+1,4))*
              prod(A0[i][v[i]] for i in range(4)) for v in permutations(range(4)))
    assert P.degree()<=20
    return P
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
    n=0;norm=norm0=1
    for a,b,c,r in permutations(labels,4):
        comp,u,v=M.opening_complement(a,b,c,r)
        for K,R,ts,ds,deg in M.openings(a,b,c,r,comp):
            data=early(K,R,ts,ds)
            x,G,V,*_=data
            d0=det(K,R,G,V,3,4)
            assert d0!=K(0)
            norm0=norm0*A.norm(d0,deg)%p
            T=at_first(K,R,ts,ds,data)
            assert T.degree()==36
            for s in labels:
                if s in (a,b,c,r):continue
                P=at_fifth(K,R,ts,ds,K(s),data)
                assert P.degree()==20
                d=det(K,R,P,T,20,38)
                assert d!=K(0)
                norm=norm*A.norm(d,deg)%p
                n+=deg
    assert n==2160 and norm0 and norm
    print(p,"1080 nonfamily openings; 2160 fifth contacts;",
          "outside-first denominator and full padded (20,38) one-head norms",norm0,norm)
