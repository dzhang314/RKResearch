#!/usr/bin/env python3
from ast import Assign,For,FunctionDef,Module,Name,parse
from itertools import permutations
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pin=dict(row.split('\t') for row in (here/'PINNED.tsv').read_text().splitlines()[1:])
def source(suffix):
    n,h=next((n,h) for n,h in pin.items() if n.endswith(suffix))
    return next(r/n/'gate.py' for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==h)
for path,h in (line.split('\t') for line in (here/'FLOOR.tsv').read_text().splitlines()[1:]):
    assert any((r.parent/path).is_file() and sha256((r.parent/path).read_bytes()).hexdigest()==h for r in roots)
print('Verified unconditional DIRK14 stage-floor statement and source.')
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])

def initial(file, stop, name):
    source=parse(file.read_text(),filename=str(file))
    pos=next(i for i,n in enumerate(source.body) if stop(n))
    m=ModuleType(name); m.__file__=str(file)
    exec(compile(Module(body=source.body[:pos],type_ignores=source.type_ignores),str(file),'exec'),m.__dict__)
    return source,m
def var(n,target):
    return isinstance(n,Assign) and any(isinstance(t,Name) and t.id==target for t in n.targets)
p=source('-no-late-clean-five-straddle-solitary-gap-exclusion')
_,S=initial(p,lambda n:isinstance(n,For),'origin_zero_solitary')
A,E,RR=S.A,S.E,S.RR
for p in (202751,202987):
    A.p=p
    labels=E.set_prime(p,direct)
    RR.init(E,p,(0,1))
    n=0;h=1
    for ts0 in permutations(labels,4):
        m,*_=S.opening_complement(*ts0)
        for K,T,ts,ds,d in S.openings(*ts0,m):
            x,G,_,_=S.measured(K,T,ts,ds)
            u=G(K(1))
            assert u!=K(0)
            h=h*A.norm(u,d)%p
            n+=d
    assert n==1080 and h
    print(p,'four proper regular roots and nonzero G(1) norm',n,h)
p=source('-no-late-raw15-fifth-closure')
tree,O=initial(p,lambda n:var(n,'tot_f'),'origin_zero_early')
f=next(n for n in tree.body if isinstance(n,FunctionDef) and n.name=='calc')
i=next(i for i,n in enumerate(f.body) if isinstance(n,FunctionDef) and n.name=='scalar4')
f.name='open_three'
f.body=f.body[:i]+parse('return Cubes,L4,L5').body
exec(compile(Module(body=[f],type_ignores=[]),str(p),'exec'),O.__dict__)
ct=[0,0]
for xyz,ints in zip(O.trips,O.brackets,strict=True):
    R0=O.rpoly(*(O.roots[i] for i in xyz))
    for k in ints:
        z=O.ref(R0,k*(O.M//10**6),(k+1)*(O.M//10**6),10**16)
        assert (z-1).sign()
        for i,j,k in permutations(xyz):
            a=O.roots[i]; b=O.roots[j]/a; c=O.roots[k]/a
            _,L4,L5=O.open_three(O.Box.get(1),b,c,z/a)
            absc=1/a
            v=L5(absc)-(1+b+c)*L4(absc)+(b+c+b*c)
            u=v.sign()
            assert u
            ct[(u+1)//2]+=1
assert sum(ct)==132
print('Late actual second ghost fixed J2(1) sign counts:',*ct)
