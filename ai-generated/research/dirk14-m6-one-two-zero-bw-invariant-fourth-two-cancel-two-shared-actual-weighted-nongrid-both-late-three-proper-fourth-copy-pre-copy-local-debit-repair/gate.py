#!/usr/bin/env python3
"""Exact finite places and genuine paired-cut tests for a sole pre-copy exterior."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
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
C=loads((here/'coeffs.json').read_text())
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

def high(K,R,b,c,U,V,X):
    one,zero=K(1),K(0); n1=R([one]); z=R([zero,one])
    t=(one,b,c); e=one/6; D=(e,U,V)
    T=(b**3/6-U)/(b-one); delta=b/2-T/b
    interp,at,taps,card=L.interp,L.at,L.taps,L.basis
    L2=card(K,t[:2],False);L3=card(K,t,False);L4c=card(K,t+(X,),False)
    M3=card(K,t,True)
    L4=interp(L2,(3*one/2,one+b+b**3*(b-2)/(12*U)))
    H=interp(L2,(one/2,delta+e*T/U))
    Y=taps(M3,(c*c/2,c**3/3+V,c**4/4+V*at(L4,c)))
    assert sum(w*d for w,d in zip(Y,D))==V*at(H,c)
    rows=((one/2,zero,zero),(T,delta,zero),Y)
    L5=interp(L3,tuple((sum(q**4*w for q,w in zip(t,row))-s**5/5)/d for row,s,d in zip(rows,t,D)))
    K1=interp(L3,tuple(sum(q*w*d for q,w,d in zip(t,row,D))/r for row,r in zip(rows,D)))
    g=taps(M3,(zero,one,at(L4,X)))
    assert at(L5,X)==sum(q**4*w for q,w in zip(t,g))
    assert at(K1,X)-X*at(H,X)==sum(d*(q-X)*w for q,d,w in zip(t,D,g))
    dx=at(H,X)-sum(d*w for d,w in zip(D,g))
    L6=interp(L4c,tuple((sum(q**5*w for q,w in zip(t,row))-s**6/6)/d for row,s,d in zip(rows,t,D))
              +(sum(q**5*w for q,w in zip(t,g)),))
    K2=interp(L4c,tuple(sum(q*q*d*w for q,d,w in zip(t,D,row))/s for row,s in zip(rows,D))
              +(sum(q*q*d*w for q,d,w in zip(t,D,g))+dx*X*X,))
    H,L4,K1,L5,K2,L6=(R(list(row)) for row in (H,L4,K1,L5,K2,L6))
    B=R(0)
    for i,(q,d) in enumerate(zip(t,D)):
        u,v=tuple(n for j,n in enumerate(t) if j!=i)
        nu=d*(q-X)/(q*(q-u)*(q-v))
        B=B+(L5-(z+u+v)*L4+z*(u+v)+u*v)*nu
    B=K2-(z+X)*K1+z*H*X-B
    s1=one+b+c; s2=b+c+b*c; s3=b*c
    J=L6-(z+s1)*L5+(z*s1+s2)*L4-z*s2-s3
    def exact_remove(f):
        assert f.degree()==3 and f(X)==zero
        if direct:
            aa=f[3]; bb=f[2]+X*aa; cc=f[1]+X*bb
            g=R([cc,bb,aa])
        else:
            g=f//(z-X)
        assert g.degree()==2 and f==(z-X)*g
        return g
    B,J=map(exact_remove,(B,J))
    rr=L.padded(K,B,J,2,2)
    assert rr!=zero
    return rr,B[2],J[2]

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:
        K,R=L.RR.B,L.RR.Poly
        def conv(a):
            assert len(a.a)<=1
            return int(a.a[0]) if a.a else 0
    else:
        R=L.fmpz_mod_poly_ctx(p)
        K=lambda v:R([v])[0]
        def conv(a):return int(a)
    count=[0,0]
    guard=[1]*4
    linear=1
    cubic=[1]*9
    for a0,b0,c0 in permutations(ns,3):
        K0,R0=K,R
        b,c=K0(b0)/K0(a0),K0(c0)/K0(a0);zero=K0(0)
        x1=ev(K0,R0,'L',(b,c,zero,zero,zero),2,1)
        x3=ev(K0,R0,'H',(b,c,zero,zero,zero),2,3)
        assert x1.degree()==1 and x3.degree()==3
        assert ugcd(K0,x1,x3).degree()==0
        assert x1[0]!=zero and x3[0]!=zero
        guard=[u*conv(v)%p for u,v in zip(guard,(x1[0],x1[1],x3[0],x3[3]))]
        for kind,poly in enumerate((x1,x3)):
            poly=tuple(conv(poly[i]) for i in range(poly.degree()+1))
            if direct:L.RR.init(L.E,p,(0,1))
            if direct and kind==0:
                parts=((poly[0]*L.E.inv(poly[1])%p,1),)
            else:
                parts=L.factors(p,poly)
            for f in parts:
                T,S,w,norm,k=L.field(p,f)
                z=T(0); b,c=T(b0)/T(a0),T(c0)/T(a0); U=w
                F=ev(T,S,'F',(b,c,U,z,z),3,2)
                D=ev(T,S,'D',(b,c,U,z,z),3,4)
                t=ugcd(T,F,D)
                count[kind]+=k
                if kind==0:
                    assert F.degree()==1 and t.degree()==0
                    linear=linear*norm(F[1])%p
                    continue
                assert F.degree()==2 and t.degree()==1
                V=-t[0]/t[1]
                assert V!=z and U!=z
                Q=ev(T,S,'Q',(b,c,U,V,z),4,2); E=ev(T,S,'E',(b,c,U,V,z),4,2)
                Sg=ugcd(T,Q,E)
                assert Q.degree()==E.degree()==2 and Sg.degree()==1
                X=-Sg[0]/Sg[1]
                distinct=(X-T(1))*(X-b)*(X-c)
                assert distinct!=z
                a,b0_,c0_=high(T,S,b,c,U,V,X)
                vs=(F[2],U,V,Q[2],E[2],distinct,a,b0_,c0_)
                assert all(q!=z for q in vs)
                cubic=[u*norm(v)%p for u,v in zip(cubic,vs)]
        if direct:L.RR.init(L.E,p,(0,1))
    assert count==[120,360] and linear and all(guard) and all(cubic)
    print(p,*count,'complete linear/cubic places; exact X collision removed in both paid high probes; pivot and quotient determinant norms:',*guard,linear,*cubic,flush=True)

