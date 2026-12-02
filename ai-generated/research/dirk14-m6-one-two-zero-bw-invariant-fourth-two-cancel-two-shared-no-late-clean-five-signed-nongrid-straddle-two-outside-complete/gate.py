#!/usr/bin/env python3
"""Two actual outside heads: second signed contact and guarded projective cancellation.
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

def idiv(R,cols,x):
    d=[R(0)]*(len(cols)-1)
    d[-1]=cols[-1]
    for j in range(len(d)-2,-1,-1):
        d[j]=cols[j+1]+x*d[j+1]
    assert cols[0]+x*d[0]==R(0)
    return tuple(d)

wiring=tuple((cols,(-1)**sum(cols[i]>cols[j] for i in range(6) for j in range(i+1,6)))
             for cols in permutations(range(6)) if all(i%3<=k<=i%3+3 for i,k in enumerate(cols)))

def resu(K,R,c,l):
    n=6
    a=[[R(0)]*i+list(reversed(v))+[R(0)]*(2-i)
       for v in (c,l) for i in range(3)]
    if not direct:
        return sum(sg*prod(a[i][k] for i,k in enumerate(cols)) for cols,sg in wiring)
    d=[R(0)]*(1<<n)
    d[0]=R(1)
    for mask in range(1,1<<n):
        i=n-mask.bit_count()
        t=R(0); sg=1
        for j in range(n):
            if (mask>>j)&1:
                t+=sg*packed(K,R,a[i][j],d[mask^(1<<j)])
                sg=-sg
        d[mask]=t
    return d[-1]

def polynomials(K,R,ts,ds,data):
    x,G,V,J,C1,P4,U0,S1,Ks,Ls=data
    H,K1,_=Ks; L4,L5,_=Ls
    f=V-x*G
    if direct:
        p=tuple(P4*J[i]-J*P4[i] for i in range(5))
        q=tuple(J*(G*(V[i]-x*G[i])-f*J[i]*S1)
                       -(V*J[i]-G*J[i-1] if i else V*J[0])*C1 for i in range(5))
        c,l=idiv(R,p,x),idiv(R,q,x)
    else:
        def diff(p,i):return sum(p[k]*x**(k-1-i) for k in range(i+1,p.degree()+1))
        c=tuple(P4*diff(J,i)-J*diff(P4,i) for i in range(4))
        l=tuple(J*(G*(diff(V,i)-x*diff(G,i))-f*diff(J,i)*S1)
                     -C1*(f*diff(J,i)-G*J[i]) for i in range(4))
    assert all(c0.degree()<=3 for c0 in c) and all(l0.degree()<=6 for l0 in l)
    F=resu(K,R,c,l)
    q5=x*P4
    def ip(p):return R([K(0)]+[p[i]/K(i+1) for i in range(p.degree()+1)])
    E0=x*U0
    if direct:
        U1=coeffs(K,R,ts,ds)
        M0=ip(E0);M1=ip(x*U1)-x*M0
        V0=U0[1]+U0[2]*L4+U0[3]*L5
        H0=H-V0; A2=G+x*H0
    else:
        m=A.row(K,ts,tuple(x**(i+1)*(K(1)/K(i+1)) for i in range(1,5)))
        w=A.row(K,ts,(K(0),K(1),L4,L5))
        M0=sum(d*z for d,z in zip(ds,m)); M1=sum((t-x)*d*z for t,d,z in zip(ts,ds,m))
        H0=H-sum(d*z for d,z in zip(ds,w))
        A2=K1-sum(t*d*z for t,d,z in zip(ts,ds,w))
    assert H0.degree()<=2 and A2.degree()<=2 and A2==G+x*H0
    B0,p=qrem(K,R,E0*H0-M0,q5); B2,q=qrem(K,R,M1+x*M0-E0*A2,q5)
    assert p==q==R(0) and B0.degree()<=1 and B2.degree()<=1
    assert B0[1]==S1*H0[2] and B2[1]==-S1*A2[2]
    a=J*f
    if direct:
        gs=[G**i for i in range(7)]
        def hom(p,n):
            assert p.degree()<=n
            r=R(0)
            for i in range(n,-1,-1):r=r*V+p[i]*gs[n-i]
            return r
        z0=C1*a*(hom(B2+x*B0,2)+S1*hom(H0,2))-C1**2*hom(G,3)+S1*a*a*hom(B0,1)
        d0=a*hom(E0,4)+hom(q5,5)*C1
        big=C1*(a*G*hom(M1,6)-d0*hom(G,3)) + S1*a*(d0*hom(H0,2)-a*G*hom(M0,5))
        assert big==hom(q5,5)*z0
        T,grem=qrem(K,R,z0,G*G)
        assert grem==R(0)
    else:
        L=V-S1*J*x
        T=H0[2]*V*L**2 + L*(B0[0]*a-(A2[2]-H0[1])*C1*V) \
            + C1*a*(B2[0]+S1*H0[0])-C1**2*((A2[1]-H0[0])*V+A2[0]*G)
    assert F.degree()<=27 and T.degree()<=12
    return F,T

for p in (202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p; RR.init(E,p,(0,1))
    n=0; norms=[1,1]
    for a,b,c,r in permutations(labels,4):
        comp,_,_=M.opening_complement(a,b,c,r)
        for K,R,ts,ds,deg in M.openings(a,b,c,r,comp):
            data=early(K,R,ts,ds)
            _,G,V,*_=data
            F,T=polynomials(K,R,ts,ds,data)
            assert F.degree()==27 and T.degree()==10
            vals=(det(K,R,G,V,3,4),det(K,R,F,T,27,12))
            assert all(v!=K(0) for v in vals)
            norms=[u*A.norm(v,deg)%p for u,v in zip(norms,vals)]
            n+=deg
    assert n==1080 and all(norms)
    print(p,n,"nonfamily openings; first outside denominator and second outside padded (27,12) norms",*norms)
