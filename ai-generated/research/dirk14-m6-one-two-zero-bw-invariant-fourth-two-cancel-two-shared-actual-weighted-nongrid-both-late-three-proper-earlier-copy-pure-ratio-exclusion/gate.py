#!/usr/bin/env python3
"""Earlier signed copies with one pure weighted ratio: actual fourth and exterior checks."""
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
A=((1,1,1,5),(1,1,0,-10),(1,0,2,-2),
   (0,1,1,5),(0,0,2,-2))
B=((2,2,1,4),(2,2,0,1),(2,1,2,2),(2,1,1,-15),(2,0,2,-6),
   (1,2,2,-9),(1,2,1,8),(1,2,0,1),(1,1,2,34),(1,1,1,-15),
   (1,0,2,-6),(0,2,2,-9),(0,2,1,4),(0,1,2,2))
def roles(y,a,b,c,j):
    return ((y,a,b,c),(a,y,b,c),(a,b,y,c))[j]
def test(K,R,a,b,c,j,k,ns,signed=False):
    one,zero=K(1),K(0);x=R([zero,one])
    ts=tuple(R([s]) if s!=x else s for s in roles(x,a,b,c,j))
    if k==1:ts=ts[0],ts[2],ts[1],ts[3]
    def ev(rules,degree):
        P,Q,T,S=ts
        return sum(P**(degree-h-i-j)*Q**h*T**i*S**j*v for h,i,j,v in rules)
    A0,B0=ev(A,3),ev(B,5)
    assert A0.degree()==1 and B0.degree()<=2
    aa=A0[1]; bb=B0(-A0[0]/aa)
    assert aa!=zero and bb!=zero
    case=((0,0,1),(2,1,0))[k][j]
    if signed:
        dz=one
        z=-b if (k==1 and j==0) else -a
    elif case==0: dz=4*a*c-a*b-b*c; z=a*b*c/dz
    elif case==1: dz=a*b+a*c+b*c; z=4*a*b*c/dz
    else: dz=4*b*c-a*b-a*c;z=a*b*c/dz
    assert dz!=zero and z!=zero and z!=one and all(t!=z for t in ns)
    t=roles(z,a,b,c,j); P,Q,Cc,S=t; e=P**3/6
    linear=L.basis(K,t[:2],False)
    ip,at,card,taps=L.interp,L.at,L.basis,L.taps
    M3,M4=card(K,t[:3],True),card(K,t,True)
    K3=card(K,t[:3],False)
    if k==0:
        U=Q**3/6
        vv=taps(M3,(zero,one,3*Cc/2))[-1]
        V=Cc**3/6-Cc/(4*vv)
    else:
        vv=2*P-3*Q+2*Cc
        U=-Q*Q*(P*Q-3*P*Cc+Q*Cc)/(6*vv); V=Cc**3/6
    assert U!=zero and V!=zero and vv!=zero
    T=(Q**3/6-U)/(P*(Q-P)); delta=Q/2-T*P/Q
    H=ip(linear,(P/2,delta+e*T/U))
    L4=ip(linear,(3*P/2,P+Q+Q**3*(Q-2*P)/(12*U)))
    Y=taps(M3,(Cc*Cc/2,Cc**3/3+V,Cc**4/4+V*at(L4,Cc)))
    ds=(e,U,V); rows=((P/2,zero,zero),(T,delta,zero),Y)
    assert sum(d*w for d,w in zip(ds,Y))==V*at(H,Cc)
    K1=ip(K3,tuple(sum(t*d*y for t,d,y in zip(t[:3],ds,r))/d
                     for r,d in zip(rows,ds)))
    L5=ip(K3,tuple((sum(t**4*v for t,v in zip(t[:3],r))-s**5/5)/d
                     for r,s,d in zip(rows,t[:3],ds)))
    def m(s):return taps(M4,(s*s/2,s**3/3,s**4/4,s**5/5))
    def g(s):return taps(M4,(zero,one,at(L4,s),at(L5,s)))
    m0=m(S); g0=g(S)
    A1=sum((r-S)*w*d for r,w,d in zip(t[:3],m0,ds))
    B1=sum((r-S)*w*d for r,w,d in zip(t[:3],g0,ds))-(at(K1,S)-S*at(H,S))
    W=-A1/B1; D=ds+(W,)
    assert sum(d*(u+W*v) for d,u,v in zip(D,m0,g0))==W*at(H,S)
    # A no-exterior through-p pure comparison.
    u0=sum(d*(r-z)*w for d,r,w in zip(D,t,m(z)))
    # An interposed first exterior, physically after all four and before p.
    q=x
    for r in t:q=q*(x-r)
    prim=R([zero]+[q[i]/(i+1) for i in range(6)])
    ps=tuple(r for r in t if r!=z); ds0=tuple(D[i] for i,r in enumerate(t) if r!=z)
    X0=R(list(ip(card(K,ps,False),tuple(-prim(r)/(d*(r-z)) for r,d in zip(ps,ds0)))))
    F=R(list(K1))-x*R(list(H))-sum(d*w*(R([r])-x) for d,w,r in zip(D,g(x),t))
    assert F.degree()<=3 and X0.degree()<=2
    rr=L.padded(K,X0,F,2,3)
    return aa,bb,dz,z,vv,U,V,B1,W,u0,X0[2],rr

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:
        K,R=L.RR.B,L.RR.Poly
        def norm(x):return x.norm()%p
    else:
        R=L.fmpz_mod_poly_ctx(p); K=lambda v:R([v])[0]
        def norm(x):return int(x)%p
    ns=tuple(map(K,ns))
    for k in (0,1):
        for j in range(3):
            out=[1]*12; n=0
            for a,b,c in permutations(ns,3):
                q=test(K,R,a,b,c,j,k,ns)
                assert all(t!=K(0) for t in q),(p,j,k,a,b,c,q)
                out=[u*norm(t)%p for u,t in zip(out,q)]
                n+=1
            assert n==120 and all(out)
            print(p,k,j,120,'proper triples with compensated fourth pivot and both original placements excluded:',*out,flush=True)
            if (k,j) not in ((0,0),(0,1),(1,0),(1,2)):continue
            out=[1]*12; n=0
            for a,b,c in permutations(ns,3):
                q=test(K,R,a,b,c,j,k,ns,signed=True)
                assert all(t!=K(0) for t in q),(p,k,j,a,b,c,q)
                out=[u*norm(t)%p for u,t in zip(out,q)]
                n+=1
            assert n==120 and all(out)
            print(p,k,j,120,'negative-clock fibres with both original placements excluded:',*out,flush=True)

