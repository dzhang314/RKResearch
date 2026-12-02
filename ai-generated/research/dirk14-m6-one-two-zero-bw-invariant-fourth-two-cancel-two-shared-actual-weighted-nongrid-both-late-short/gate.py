#!/usr/bin/env python3
"""Exact fixed-clock geometry of the both-late nongrid pair before the third proper."""
from ast import Assign,Module,Name,parse
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-raw15-fifth-closure'))
file=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
          sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
T=parse(file.read_text(),filename=str(file))
pos=next(i for i,n in enumerate(T.body) if isinstance(n,Assign) and
          any(isinstance(q,Name) and q.id=='roots' for q in n.targets))
O=ModuleType('exact_clock_boxes'); O.__file__=str(file)
exec(compile(Module(body=T.body[:pos+1],type_ignores=T.type_ignores),str(file),'exec'),O.__dict__)
B=O.Box.get
rs=O.roots
assert len(rs)==6 and all((B(1)-r).sign()==r.sign()==1 for r in rs)
assert all((rs[j]-rs[i]).sign()==1 for i,j in combinations(range(6),2))

def coeff_products(A,B):
    u={}
    for a,x in A.items():
        for b,y in B.items():
            k=tuple(i+j for i,j in zip(a,b))
            u[k]=u.get(k,F(0))+x*y
    return {k:v for k,v in u.items() if v}
def primitive(n,aa):
    A={(n,0,0,0):F(1)}
    for i in aa:
        a=[0]*4;a[i]=1
        A=coeff_products(A,{(1,0,0,0):F(1),tuple(a):F(-1)})
    B0={}
    for (k,a,b,z),v in A.items():
        ix=(a,b,z+k+1)
        B0[ix]=B0.get(ix,F(0))+v/(k+1)
    return {k:v for k,v in B0.items() if v}
assert primitive(1,(1,3))=={(1,0,3):F(1,6),(0,0,4):F(-1,12)}
assert primitive(2,(1,3))=={(1,0,4):F(1,12),(0,0,5):F(-1,20)}
assert primitive(1,(1,2,3))=={(1,0,4):F(1,12),(0,1,4):F(1,12),
                              (1,1,3):F(-1,6),(0,0,5):F(-1,20)}
assert primitive(2,(1,2,3))=={(1,0,5):F(1,20),(0,1,5):F(1,20),
                              (1,1,4):F(-1,12),(0,0,6):F(-1,30)}
hist=[0,0]; ends=[0,0]
for i,j in combinations(range(6),2):
    a,b=rs[i],rs[j]
    s=a+b; p=a*b
    g=(s*s-5*p) if direct else (a*a-3*a*b+b*b)
    assert g.sign()
    d=((5*s)**2-120*p) if direct else 5*(5*a*a-14*a*b+5*b*b)
    sg=d.sign()
    assert sg
    hist[(sg+1)//2]+=1
    if sg<0:continue
    rr=d.sqrt()
    z0,z1=(5*s-rr)/6,(5*s+rr)/6
    assert (z1-z0).sign()==1
    for z in (z0,z1):
        assert z.sign()==1
        v=(z-1).sign()
        assert v
        ends[(v+1)//2]+=1
        assert all((z-q).sign() for q in rs)
        assert (5*p-z*z).sign()
        if direct:
            assert not (3*z*z-5*s*z+10*p).sign()
        else:
            assert not (z*(3*z-5*s)+10*p).sign()
print('Four exact anchored primitive formulas; all 15 golden-ratio pair guards nonzero.')
print('Ordered-by-value proper pairs with negative/positive discriminant:',*hist)
print('Complete real two-proper nongrid clock candidates below/above reflected 1:',*ends)
assert sum(hist)==15 and sum(ends)==2*hist[1]
