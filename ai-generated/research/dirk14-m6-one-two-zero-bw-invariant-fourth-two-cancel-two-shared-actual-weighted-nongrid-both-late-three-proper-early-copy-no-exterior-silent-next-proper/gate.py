#!/usr/bin/env python3
"""Full exact silent next proper on the earlier, exterior-free physical tail."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
n,d=next((n,d) for n,d in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
parent=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
            sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
src=parent/'gate.py'
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(t,For) for t in tree.body[:-1])
L=ModuleType('moment_engine');L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)
if not direct:from flint import fmpz_mod_poly_ctx

def poly_quart(a,b,c,r,p):
    # Symmetric quartic after the nonzero proper Vandermonde is removed.
    s=a+b+c;t=a*b+a*c+b*c;h=a*b*c
    return (
        140*h*r**4-90*t*r**5+60*s*r**6-40*r**7,
        -700*h*r**3+425*t*r**4-270*s*r**5+170*r**6,
        1300*h*r*r-745*t*r**3+447*s*r**4-260*r**5,
        -1050*h*r+565*t*r*r-315*s*r**3+162*r**4,
        300*h-150*t*r+75*s*r*r-30*r**3
    )

def three(K,R,b,c,r,z):
    a=K(1);ts=(a,b,c)
    lo=[]
    for j,t in enumerate(ts):
        u,v=tuple(w for i,w in enumerate(ts) if j!=i)
        val=-2*r**3+3*(u+v+z)*r*r-5*(u*v+u*z+v*z)*r+10*u*v*z
        den=t*(t-u)*(t-v)
        lo.append((t-r)*den/val)
    a,b,c=ts
    lo=tuple(v*w for v,w in zip(lo,(b-c,c-a,a-b)))
    return lo

def forms(K,R,b,c,z,rb,rc,position):
    one,zero=K(1),K(0);u=R([zero,one]); s=lambda x:R([x])
    P,Q,T,S=((z,one,b,c),(one,z,b,c),(one,b,z,c))[position]
    t=(P,Q,T)
    E=P**3/6
    if position==0:U,V,W=u,u*rb,u*rc
    elif position==1:U,V,W=u,s(rb*E),s(rc*E)
    else:U,V,W=s(rb*E),u,s(rc*E)
    D=(s(E),U,V)
    ip,at,card,taps=L.interp,L.at,L.basis,L.taps
    M3,M4=card(K,t,True),card(K,t+(S,),True)
    J2,J3=card(K,t[:2],False),card(K,t,False)
    T0=(s(Q**3/6)-U)*(one/(P*(Q-P)))
    delta=s(Q/2)-T0*(P/Q)
    HH=ip(J2,(U*(P/2),U*delta+T0*E))
    LL=ip(J2,(U*(3*P/2),U*(P+Q)+Q**3*(Q-2*P)/12))
    Y=taps(M3,(U*(T*T/2),U*(s(T**3/3)+V),U*(T**4/4)+V*at(LL,T)))
    F=sum(d*w for d,w in zip(D,Y))-V*at(HH,T)
    kk=ip(J3,(U*V*(P*P/2),V*(U*delta*Q+T0*E*P),sum(t0*d*y for t0,d,y in zip(t,D,Y))))
    ll=ip(J3,(U*V*(9*P*P/5),V*(T0*(P**4)+delta*(Q**4)-Q**5/5),sum(t0**4*y for t0,y in zip(t,Y))-U*(T**5/5)))
    A=taps(M4,(U*V*(S*S/2),U*V*(s(S**3/3)+W),U*V*(S**4/4)+W*V*at(LL,S),U*V*(S**5/5)+W*at(ll,S)))
    T0=V*at(HH,S)
    G=sum(d*w for d,w in zip(D+(W,),A))-W*T0
    J=sum(d*w*(t0-S) for t0,d,w in zip(t,D,A))-W*(at(kk,S)-S*T0)
    def shift(v,n):
        assert all(v[i]==zero for i in range(n))
        return R([v[i] for i in range(n,v.degree()+1)])
    if position==0:
        F,G,J=shift(F,1),shift(G,2),shift(J,2)
    assert max(F.degree(),G.degree(),J.degree())<=2
    def dd(f,g):
        A=L.syl(f,g,2,2,zero)
        if not direct:return L.detring(K,A)
        return sum((-1)**sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))*prod(A[i][t[i]] for i in range(4))
                   for t in permutations(range(4)))
    return dd(F,G),dd(F,J),dd(G,J),F,G,J

for p in (202751,202987):
    nodes=L.prime_nodes(p)
    n=0; lead_prod=1;out=[[1]*3 for _ in range(3)]; count=[[0,0,0] for _ in range(3)]
    for a,b0,c0,r0 in permutations(nodes,4):
        b,c,r=(t*pow(a,-1,p)%p for t in (b0,c0,r0))
        coeff=[u%p for u in poly_quart(1,b,c,r,p)]
        assert coeff[-1]
        lead_prod=lead_prod*coeff[-1]%p
        mv=pow(coeff[-1],-1,p)
        if direct:
            parts=(tuple(v*mv%p for v in coeff),)
        else:
            pp=fmpz_mod_poly_ctx(p)(coeff); lead,factors=pp.factor()
            assert int(lead)==coeff[-1]
            parts=tuple(f for f,k in factors for _ in range(k))
        for f in parts:
            K,R,z,nm,d=L.field(p,f)
            zero=K(0)
            dz=prod(z-K(t) for t in (0,1,b,c,r))
            assert dz!=zero
            assert nm(dz)
            D=three(K,R,K(b),K(c),K(r),z)
            rb,rc=(v/D[0] for v in D[1:])
            assert all(nm(u) for u in D)
            for slot in range(3):
                F,G,H,*_=forms(K,R,K(b),K(c),z,rb,rc,slot)
                for k,u in enumerate((F,G,H)):
                    val=nm(u)%p if u!=zero else 0
                    if val:out[slot][k]=out[slot][k]*val%p; count[slot][k]+=d
                assert all(u!=zero and nm(u)%p for u in (F,G,H))
            n+=d
    assert n==1440 and lead_prod and all(v==n for row in count for v in row)
    print(p,n,'full quartic degrees, all three earlier positions; leading product',lead_prod,
          'and unit padded determinant norms',out,flush=True)

