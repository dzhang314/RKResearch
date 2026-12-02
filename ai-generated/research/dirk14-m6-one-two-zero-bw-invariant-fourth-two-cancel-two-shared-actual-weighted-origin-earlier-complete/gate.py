#!/usr/bin/env python3
"""Earlier origin: literal fixed-clock own diagonal and five-row exact checks."""
from ast import parse,Module,For,FunctionDef,Return
from hashlib import sha256
from itertools import permutations
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-straddle-quartic'))
sc=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
          sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
G=parse(sc.read_text(),filename=str(sc))
assert isinstance(G.body[-1],For) and not any(isinstance(n,For) for n in G.body[:-1])
f=next(n for n in G.body if isinstance(n,FunctionDef) and n.name=='quartic')
assert isinstance(f.body[-1],Return) and [v.id for v in f.body[-1].value.elts]==['a','b','Pi','Q','q6']
f.body[-1]=parse('return a,b,c,d').body[0]
O=ModuleType('guarded_straddle_quartic'); O.__file__=str(sc)
exec(compile(Module(body=G.body[:-1],type_ignores=G.type_ignores),str(sc),'exec'),O.__dict__)
A,E,RR,M=O.A,O.E,O.RR,O.M
assert O.direct==direct

def first(K,R,ts,ds,d):
    x,G,V,J,C_1,P4,U0,S1,Ks,Ls=d
    H,K1,K2=Ks; L4,L5,L6=Ls
    one=K(1)
    assert S1!=K(0) and P4(one)!=K(0)
    if direct:assert S1.inverse()*S1==1
    rhs0=tuple(one/(k+1) for k in range(1,5))
    rhs1=(K(0),K(1),L4(one),L5(one))
    m=A.row(K,ts,rhs0)
    g=A.row(K,ts,rhs1)
    v0=sum(d*u for d,u in zip(ds,g))
    M0=sum(d*u for d,u in zip(ds,m))
    M1=sum((t-one)*d*u for t,d,u in zip(ts,ds,m))
    Uz=U0(one)
    H0=H(one)-v0
    Gz=G(one)
    c=P4(one)
    X=(one-x)*J; Y=c*C_1
    if direct:
        DZ=Uz*X+Y
        T=Y*(M1*X-DZ*Gz)+c*S1*X*(DZ*H0-X*M0)
    else:
        T=Y*((M1-Uz*Gz)*X-Y*Gz)+c*S1*X*((Uz*H0-M0)*X+Y*H0)
    v=V-G
    assert v.degree()==4 and T.degree()<=8
    return O.det(K,R,v,T,4,8)

for p in (202751,202987):
    labels=E.set_prime(p,direct); A.p=p; RR.init(E,p,(0,1))
    n0=n1=0; v0=v1=1
    for ns in permutations(labels,4):
        c,*_=M.opening_complement(*ns)
        for K,R,ts,ds,d in M.openings(*ns,c):
            ds0=O.early(K,R,ts,ds)
            a=first(K,R,ts,ds,ds0)
            n0+=d
            assert a!=K(0)
            v0=v0*A.norm(a,d)%p
            for s in labels:
                if s in ns:continue
                a,b,c1,d1=O.quartic(K,R,ts,ds,K(s),ds0)
                w=A.syl(K,a+b,c1+d1,2,2)
                n1+=d
                assert w!=K(0)
                v1=v1*A.norm(w,d)%p
    assert (n0,n1)==(1080,2160) and v0 and v1
    print(p,'actual first outside placements and (4,8) norm:',n0,v0)
    print(p,'actual no-outside fifth placements and (2,2) norm:',n1,v1)
