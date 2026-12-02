#!/usr/bin/env python3
"""Exact fourth-copy projection, retaining all exceptional pure pivots."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations,product
from math import prod
from sys import argv
from pathlib import Path
from os import environ,pathsep
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-three-proper-two-exterior-first-copy-fourth'))
f=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
       sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
q=parse(f.read_text(),filename=str(f))
assert isinstance(q.body[-1],For) and not any(isinstance(t,For) for t in q.body[:-1])
J4=ModuleType('prior_clock_ring');J4.__file__=str(f)
exec(compile(Module(body=q.body[:-1],type_ignores=q.type_ignores),str(f),'exec'),J4.__dict__)
J,C=J4.J,J4.C
if direct:E,RR=J4.E,J4.RR
else:from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

def syl(f,g,a,b,zero):
    assert f.degree()<=a and g.degree()<=b
    return J.syl_rows(tuple(f[i] for i in range(a,-1,-1)),
                      tuple(g[i] for i in range(b,-1,-1)),zero)
def padded(K,f,g,m,n):
    a,b=f.degree(),g.degree()
    if not direct: return J.gaussdet(K,syl(f,g,m,n,K(0)))
    if a<0 or b<0 or (a<m and b<n):return K(0)
    if a<m:return ((-1)**(m*n))*padded(K,g,f,n,m)
    accum=f[m]**(n-b)
    while g.degree()>0:
        r=f.rem(g)
        if not r:return K(0)
        a,b,c=f.degree(),g.degree(),r.degree()
        accum=accum*((-1)**(a*b))*g[b]**(a-c)
        f,g=g,r
    return accum*g[0]**f.degree()
def detring(R,rows):
    n=len(rows); out=[R(1)]+[R(0)]*((1<<n)-1)
    for r in range(1,1<<n):
        cols=[i for i in range(n) if r>>i&1]
        pos=len(cols)-1
        out[r]=sum((-1)**(pos-j)*rows[pos][i]*out[r^(1<<i)] for j,i in enumerate(cols))
    return out[-1]
def basis(K,ts,anchored):
    one,zero=K(1),K(0)
    factors=[]
    for t in ts:
        coeff=[one]; den=t if anchored else one
        for s in ts:
            if s==t:continue
            coeff=[(coeff[i-1] if i else zero)-s*(coeff[i] if i<len(coeff) else zero) for i in range(len(coeff)+1)]
            den=den*(t-s)
        factors.append(tuple(v/den for v in coeff))
    if direct and anchored:
        n=len(ts)
        A=[[t**(i+1) for t in ts]+[K(int(j==i)) for j in range(n)] for i in range(n)]
        for i in range(n):
            v=one/A[i][i]
            A[i]=[x*v for x in A[i]]
            for j in range(n):
                if i==j:continue
                v=A[j][i]
                A[j]=[x-v*y for x,y in zip(A[j],A[i])]
        out=tuple(tuple(r[n:]) for r in A)
        assert out==tuple(factors)
        return out
    return tuple(factors)
def taps(M,rhs):
    return tuple(sum(x*y for x,y in zip(rhs,r)) for r in M)
def at(p,t):
    u=0
    for v in reversed(p):u=u*t+v
    return u
def interp(L,vs):
    return tuple(sum(q*v[i] for q,v in zip(vs,L)) for i in range(len(L)))

def figures(K,R,a,b,c,branch):
    one,zero=K(1),K(0)
    x=R([zero,one]); zz=R(0); e=a**3/6
    S=(a,b,c); ts=S+(one,)
    M3=basis(K,S,True); M4=basis(K,ts,True)
    L2=basis(K,(a,b),False); L3=basis(K,S,False)
    m=taps(M4,(one/2,one/3,one/4,one/5))
    A,B,Cc=tuple((s-one)*w for s,w in zip(S,m))
    if branch=='c':
        assert Cc==zero and B!=zero
        U,V=R([-e*A/B]),x
        assert U[0]!=zero
    else:
        assert Cc!=zero
        U,V=x,-(R([e*A])+x*B)*(one/Cc)
        if branch=='a':
            assert A==zero and B!=zero and V[0]==zero and V[1]!=zero
        elif branch=='b':
            assert B==zero and A!=zero and V.degree()==0 and V[0]!=zero
        else:
            assert A!=zero and B!=zero
    T=(R([b**3/6])-U)*(one/(a*(b-a)))
    delta=R([b/2])-T*(a/b)
    l=interp(L2,(U*(3*a/2),U*(a+b)+b**3*(b-2*a)/12))
    h=interp(L2,(U*(a/2),U*delta+e*T))
    y=taps(M3,(U*(c*c/2),V*U+U*(c**3/3),V*at(l,c)+U*(c**4/4)))
    ds=(R([e]),U,V)
    F=sum(a*b for a,b in zip(y,ds))-V*at(h,c)
    K1=interp(L3,(V*(U*(a*a/2)),V*(U*delta*b+e*T*a),sum(d*w*t for d,w,t in zip(ds,y,S))))
    L5=interp(L3,(V*(U*(9*a*a/5)),V*(T*(a**4)+delta*(b**4)-b**5/5),sum(w*t**4 for w,t in zip(y,S))-U*(c**5/5)))
    gr=taps(M4,(zz,V*U,V*at(l,one),at(L5,one)))
    G=sum(d*w*(t-one) for d,w,t in zip(ds,gr,S))-at(K1,one)+V*at(h,one)
    return F,G,(A,B,Cc),ds

def factors(p,poly):
    degree=len(poly)-1
    if direct:
        f=E.sc(poly,E.inv(poly[-1]))
        roots=tuple(w for w in range(p) if E.at(f,w)==0)
        fs=[]
        t=f
        for w in roots:
            g=(-w%p,1)
            t,r=RR.quotrem(t,g)
            assert not r
            fs.append(g)
        if len(t)>1:fs.append(t)
        assert RR.squarefree(f)==f and E.prodpoly(fs)==f
        assert sum(len(g)-1 for g in fs)==degree
        return tuple(fs)
    R0=fmpz_mod_poly_ctx(p)
    u,fs=R0(list(poly)).factor()
    assert int(u)==poly[-1]%p and sum(t.degree() for t,j in fs)==degree and all(j==1 for t,j in fs)
    return tuple(t for t,j in fs)

def quad(p,a,b):
    return factors(p,(10*a*b%p,-5*(a+b)%p,3))

def prime_nodes(p):
    if direct:
        nodes=E.set_prime(p,True); RR.init(E,p,(0,1)); return nodes
    R0=fmpz_mod_poly_ctx(p)
    u,fs=R0(list(C.D)).factor()
    assert int(u)==429 and len(fs)==6 and all(f.degree()==j==1 for f,j in fs)
    return tuple(sorted(int(-f[0]/f[1]) for f,j in fs))

def field(p,f):
    if direct:
        k=len(f)-1; RR.init(E,p,f)
        K,R,z=RR.B,RR.Poly,RR.B((0,1))
        def norm(r):return r.norm()%p
    else:
        k=f.degree()
        K=fq_default_ctx(modulus=f,var='z',check_prime=False,check_modulus=False)
        R,z=fq_default_poly_ctx(K),K.gen()
        def norm(r):return int(r**((p**k-1)//(p-1)))%p
    return K,R,z,norm,k

for p in (202751,202987):
    ns=prime_nodes(p)
    parts={q:quad(p,*q) for q in combinations(ns,2)}
    for branch,indices in (('c',(0,1)),('b',(0,2)),('a',(1,2))):
        count=0; weights=[1]*6
        for nodes in permutations(ns,3):
            a0,b0,c0=nodes
            for f in parts[tuple(sorted(nodes[i] for i in indices))]:
                K,R,z,norm,k=field(p,f)
                zero=K(0)
                assert z!=zero and z!=K(1) and all(z!=K(t) for t in ns)
                a,b,c=(K(t)/z for t in nodes)
                F,G,(A,B,Cc),(e,U,V)=figures(K,R,a,b,c,branch)
                if branch=='c':
                    guards=(A,B,U[0])
                elif branch=='b':
                    guards=(A,Cc,V[0])
                else:
                    guards=(B,Cc,V[1])
                    assert F[0]==G[0]==zero and F.degree()<=3 and G.degree()<=3
                    F,G=(R([f[i] for i in range(1,4)]) for f in (F,G))
                assert F.degree()==G.degree()==2
                gs=guards+(F[2],G[2],padded(K,F,G,2,2))
                assert all(t!=zero for t in gs)
                weights=[u*norm(v)%p for u,v in zip(weights,gs)]
                count+=k
        assert count==240 and all(weights)
        print(p,branch,count,'complete quadratic-pivot places; three paid pivots, both leading and padded resultant norms:',*weights)

