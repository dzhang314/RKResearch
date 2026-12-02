#!/usr/bin/env python3
"""Boundaries of the exact base-point cubic from the two protected means."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations
from json import loads
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
L=ModuleType('fixed_exact_clock_library'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)
mn,hh=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-interposed-exterior-mean'))
loc=next(r/mn for r in roots if (r/mn/'SHA256SUMS').is_file() and
         sha256((r/mn/'SHA256SUMS').read_bytes()).hexdigest()==hh)
C=loads((loc/'coeffs.json').read_text())
C['S']=loads((here/'base-cubic.json').read_text())
def ev(K,R,key,vals,ivar,n):
    z=K(0); a=[z]*(n+1)
    ps=[tuple(t**j for j in range(25)) for t in vals]
    for m,n0,d in C[key]:
        x=K(n0)/K(d)
        for i,v in enumerate(m):
            if i!=ivar:x=x*ps[i][v]
        a[m[ivar]]=a[m[ivar]]+x
    return R(a)
def ugcd(K,f,g):
    if not direct:return f.gcd(g)
    while g.degree()>=0:f,g=g,f.rem(g)
    return f*(K(1)/f[f.degree()]) if f.degree()>=0 else f

def contact(K,R,b,c,U,V,z):
    one,zero=K(1),K(0); x=R([zero,one])
    ts=(one,b,c); T=ts+(z,);e=one/6; D=(e,U,V)
    T0=(b**3/6-U)/(b-one); delta=b/2-T0/b
    interp,at,taps,card=L.interp,L.at,L.taps,L.basis
    M3=card(K,ts,True); M4=card(K,T,True)
    J2,J3=card(K,ts[:2],False),card(K,ts,False)
    L4=interp(J2,(3*one/2,one+b+b**3*(b-2)/(12*U)))
    H=interp(J2,(one/2,delta+e*T0/U))
    Y=taps(M3,(c*c/2,c**3/3+V,c**4/4+V*at(L4,c)))
    assert sum(w*d for w,d in zip(Y,D))==V*at(H,c)
    rows=((one/2,zero,zero),(T0,delta,zero),Y)
    L5=interp(J3,tuple((sum(t**4*w for t,w in zip(ts,row))-s**5/5)/d for row,s,d in zip(rows,ts,D)))
    K1=interp(J3,tuple(sum(t*w*d for t,w,d in zip(ts,row,D))/r for row,r in zip(rows,D)))
    m=taps(M4,(z*z/2,z**3/3,z**4/4,z**5/5))
    def g(y):return taps(M4,(zero,one,at(L4,y),at(L5,y)))
    gz=g(z)
    M0=sum(d*(t-z)*w for d,t,w in zip(D,ts,m))
    M1=sum(d*t*(t-z)*w for d,t,w in zip(D,ts,m))
    B1=sum(d*(t-z)*w for d,t,w in zip(D,ts,gz))-(at(K1,z)-z*at(H,z))
    assert M0!=zero and B1!=zero
    W=-M0/B1; X=M1/M0
    s4=tuple(u+W*v for u,v in zip(m,gz))
    actual4=sum(d*w for d,w in zip(D+(W,),s4))-W*at(H,z)
    B=at(K1,X)-X*at(H,X)-sum(d*(t-X)*w for d,t,w in zip(D+(W,),T,g(X)))
    q=x
    for t in T:q=q*(x-t)
    P=R([zero]+[q[i]/(i+1) for i in range(6)])
    Q=at(interp(J3,tuple(-P(t)/(d*(t-z)) for t,d in zip(ts,D))),X)
    return (M0,B1,B)

def chi(p,ns):
    a,b,c=ns
    return L.factors(p,(-10*a*b*c%p,5*(a*b+a*c+b*c)%p,-3*(a+b+c)%p,2))

for p in (202751,202987):
    ns=L.prime_nodes(p); parts={q:chi(p,q) for q in combinations(ns,3)}
    if direct:
        K0,R0=L.RR.B,L.RR.Poly
        def norm0(r):return r.norm()%p
    else:
        R0=L.fmpz_mod_poly_ctx(p)
        K0=lambda v:R0([v])[0]
        def norm0(r):return int(r)%p
    a0checks=[1]*7; cchecks=[1]*9; edges=[[1]*3 for j in range(3)]; alln=0
    for a0,b0,c0 in permutations(ns,3):
        if direct:L.RR.init(L.E,p,(0,1))
        a,b,c=map(K0,(a0,b0,c0)); b,c=b/a,c/a
        zero=K0(0); u,v=b*b/6,c*c/6
        yy=ev(K0,R0,'S',(b,c,zero,zero,zero),2,3)
        dy=R0([i*yy[i] for i in (1,2,3)])
        assert yy.degree()==3 and ugcd(K0,yy,dy).degree()==0
        F=ev(K0,R0,'F',(b,c,u,zero,zero),3,2); G=ev(K0,R0,'R',(b,c,u,zero,zero),4,2)
        assert F(v)==G[0]==zero
        bchecks=(yy[3],yy[0],yy(u),F[2],G[2],F[1]+2*F[2]*v,G[1])
        assert all(w!=zero for w in bchecks)
        a0checks=[x*norm0(w)%p for x,w in zip(a0checks,bchecks)]
        for k in parts[tuple(sorted((a0,b0,c0))) ]:
            K,R,z0,norm,dg=L.field(p,k)
            zero,one=K(0),K(1); a=K(a0); b=K(b0)/a;c=K(c0)/a; z0=z0/a
            ts=(one,b,c)
            assert z0!=zero and all(z0!=K(t)/a for t in ns)
            def mk(t,u,v):return (-3*z0*z0+5*(u+v)*z0-10*u*v)/(t*(t-u)*(t-v))
            g=tuple(mk(t,*(r for r in ts if r!=t)) for t in ts)
            assert all(t!=zero for t in g)
            U=-(c-one)*g[0]/(6*(c-b)*g[1]); V0=(b-one)*g[0]/(6*(c-b)*g[2])
            F=ev(K,R,'F',(b,c,U,zero,zero),3,2); S=ev(K,R,'R',(b,c,U,zero,zero),4,2)
            assert F.degree()==S.degree()==2 and F(V0)==S(z0)==zero
            V1=-F[1]/F[2]-V0; z1=-S[1]/S[2]-z0
            assert all(z1!=K(t)/a for t in ns)
            assert ev(K,R,'S',(b,c,zero,zero,zero),2,3)(U)==zero
            chk=(g[0],g[1],g[2],U,V0,F[2],S[2],V1-V0,z1-z0)
            assert all(t!=zero for t in chk)
            cchecks=[u*norm(t)%p for u,t in zip(cchecks,chk)]
            for i,(V,z) in enumerate(((V1,z0),(V0,z1),(V1,z1))):
                assert U!=zero and V!=zero and z!=zero
                v=contact(K,R,b,c,U,V,z)
                assert all(t!=zero for t in v)
                edges[i]=[a*norm(t)%p for a,t in zip(edges[i],v)]
            alln+=dg
    assert alln==360 and all(a0checks) and all(cchecks) and all(map(all,edges))
    print(p,120,alln,'complete proper/cubic places; base, two simple roots, and three signed-edge norms:',*a0checks,*cchecks,*(r for v in edges for r in v),flush=True)

