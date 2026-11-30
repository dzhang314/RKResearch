#!/usr/bin/env python3
"""Fixed endpoint arbitrary signed-only head, and early fixed-clock headed fit: exact path, including real forbidden factors."""
from itertools import permutations
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from runpy import run_path
from math import prod
here=Path(__file__).resolve().parent
NAME="dirk14-m5-zero-pool-grid-escape-late-theta-exclusion"
rows=dict(l.split("\t") for l in (here/"PINNED.tsv").read_text().splitlines()[1:])
bases=tuple(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
source=next(b/NAME for b in bases if (b/NAME/"SHA256SUMS").is_file()
            and sha256((b/NAME/"SHA256SUMS").read_bytes()).hexdigest()==rows[NAME])
late=run_path(str(source/"replay.py"))
b=late["b"]
EXPECTED={202751:(94999,42272,190875,83063),202987:(120257,43625,39414,193760)}
for p in (202751,202987):
    roots=b.fixed_roots(p)[0];products=[1]*4;count=0
    inv=lambda a:b.inv(a,p)
    for xs in permutations(roots,5):
        xs4=xs[:4];theta=1
        f=late['prefix'](xs,4,p)
        I=[b.primitive(f,x,p) for x in xs4]
        J=[b.primitive([0]+f,x,p) for x in xs4]
        assert all(I)
        DD=[v*inv(u*prod(x-y for y in xs4 if y!=x))%p for x,u,v in zip(xs4,I,J)]
        S0=sum(DD)%p;S1=sum(x*v for x,v in zip(xs4,DD))%p
        assert S0
        mu=S1*inv(S0)%p
        assert mu not in xs4
        if b.nmod_poly is not None:
            fp=b.nmod_poly(f,p);x=b.nmod_poly([0,1],p)
            h=fp.integral();j=(fp*x).integral()
            out=[j(t)/h(t)*inv(prod(t-u for u in xs4 if u!=t)) for t in xs4]
            assert [int(v) for v in out]==DD
        BBB,R=late['profile'](xs,theta,p)
        a0,a1,a2=R(f,mu)
        assert a2
        eta=[-a0*inv(a2)%p,-a1*inv(a2)%p]
        def affine(g):
            return b.add(g[:2],b.smul(eta,g[2],p),p)
        def compose(P):
            Z=[]
            for (i,j),v in P.items():
                pol=b.product((eta for _ in range(j)),p)
                Z=b.add(Z,[0]*i+b.smul(pol,v,p),p)
            return Z
        U0,U1,Um=[affine(R(f,t)) for t in (0,1,-1)]
        q1=b.smul(b.add(U1,b.smul(Um,-1,p),p),inv(2),p)
        l=b.add(U1,b.smul(b.add(U0,q1,p),-1,p),p)
        t=b.add(q1,b.smul(l,mu,p),p)
        assert U0==b.smul(t,-mu,p)
        assert affine(R(f,2))==b.add(b.smul(l,4,p),b.add(b.smul(q1,2,p),U0,p),p)
        AA=list(map(affine,BBB))
        assert AA[0]==[1]
        assert b.add(b.smul(l,xs[0],p),t,p)==[-I[0]*inv(xs[0]-mu)%p]
        roots_B=[-v[0]*inv(v[1])%p for v in AA[1:4]]
        assert len(set(roots_B))==3
        cache={}
        for i,y in enumerate(xs):
            for j in range(i+1):
                p0=b.anchored_cardinal(xs,i,j,p)
                cache[i,j]=(p0,b.primitive(p0,y,p))
        H=[]
        for indices,m in [((0,1,2,3),4),((0,1,2,4),5)]:
            f0,f1=[late['head_fit'](xs,indices,BBB,R,w,p,cache)
                   for w in (lambda y:1,lambda y:y)]
            T=b.add(b.mul(l,compose(f1),p),b.mul(t,compose(f0),p),p)
            assert len(T)<=m+1
            if b.nmod_poly is not None:
                pol=lambda A:b.nmod_poly(A,p)
                x=pol([0,1]);e=pol(eta)
                direct=lambda P:sum(v*x**i*e**j for (i,j),v in P.items())
                assert pol(T)==pol(l)*direct(f1)+pol(t)*direct(f0)
            for r in roots_B:
                T=late['divide_linear'](T,r,p)
            H.append(T)
        assert len(H[0])<=2 and len(H[1])<=3
        d=late['determinant'](late['matrix_sylvester'](H[0],H[1],1,2),p,True)
        assert d,(p,xs)
        if b.nmod_poly is not None:
            v,w=[b.nmod_poly(q,p) for q in H]
            assert v.gcd(w).degree()==0
            if (v.degree(),w.degree())==(1,2):assert int(v.resultant(w))==d
        products=[a*v%p for a,v in zip(products,(S0,a2,d,prod(y-mu for y in xs4)))]
        count+=1
    assert count==720
    assert tuple(products)==EXPECTED[p]
    print(f"{p}: fixed debit at 1, all {count} first-five tuples; companion/pivot/padded resultant/clock products {tuple(products)}.")
if environ.get("RK_M5_REPLAY_PARENT")=="1":
    for p,v in late["EXPECT"].items():
        late["run"](p,v)

earlyname="dirk14-m5-zero-pool-grid-escape-early-theta-exclusion"
earlypath=next(base/earlyname for base in bases if (base/earlyname/"SHA256SUMS").is_file()
               and sha256((base/earlyname/"SHA256SUMS").read_bytes()).hexdigest()==rows[earlyname])
early=run_path(str(earlypath/"replay.py"))
for p,expected in ((202751,117376),(202987,40076)):
    roots=b.fixed_roots(p)[0];products=[1,1];n=0
    for xs in permutations(roots,4):
        for i,theta in enumerate(xs[:2]):
            assert (xs[0]-2*theta)%p
            B,R=early["profile"](xs,theta,0,p)
            h=early["head_fit"](xs,B,R,lambda y:y-theta,p)
            assert len(h)==1 and h[0]
            products[i]=products[i]*h[0]%p
        n+=1
    assert n==360 and products==[expected,expected]
    print(f"{p}: each early position, {n} first-four tuples; headed products {tuple(products)}.")
