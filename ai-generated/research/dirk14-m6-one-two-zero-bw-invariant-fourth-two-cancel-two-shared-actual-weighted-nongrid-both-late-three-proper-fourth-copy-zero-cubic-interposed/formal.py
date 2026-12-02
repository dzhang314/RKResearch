#!/usr/bin/env python3
"""Exact characteristic-zero factor for the zero-cubic fourth copy."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from sys import argv
assert argv[1:] in ([],['direct'])
direct0=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
src=next(r/name/'formal.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
data=src.read_text()
assert data.count('\nP=Rat(1);')==1 and data.count('("a","b","x","u")')==1
exec(data.split('\nP=Rat(1);')[0].replace('("a","b","x","u")','("a0","b0","c0","z0")'))
assert direct==direct0
A,B,Cc,Z=C.gens()
a0,b0,c0,z0=map(Rat,(A,B,Cc,Z)); z=Rat(1)
a,b,c=(k/z0 for k in (a0,b0,c0)); S=(a,b,c); ns=S+(z,); e=a**3/6

def solve(ts,rhs):
    if not direct:return row(ts,rhs)
    m=len(ts); mat=[[t**i for t in ts]+[rhs[i-1]] for i in range(1,m+1)]
    for i in range(m):
        u=1/mat[i][i]
        mat[i]=[x*u for x in mat[i]]
        for j in range(m):
            if j==i:continue
            u=mat[j][i]
            mat[j]=[x-u*y for x,y in zip(mat[j],mat[i])]
    return tuple(r[-1] for r in mat)

def affine(x,y,t):
    if not direct:return fit((a,b),(x,y),t)
    return x+(t-a)*(y-x)/(b-a)

m=solve(ns,(z/2,z/3,z/4,z/5))
U=-e*(c-a)*m[0]/((c-b)*m[1])
V=e*(b-a)*m[0]/((c-b)*m[2])
t=(b**3/6-U)/(a*(b-a)); de=b/2-a*t/b
Lc=affine(3*a*U/2,U*(a+b)+b**3*(b-2*a)/12,c)
Hc=affine(U*a/2,U*de+e*t,c)
Y=solve(S,(U*c**2/2,U*(c**3/3+V),U*c**4/4+V*Lc))
F=sum(y*d for y,d in zip(Y,(e,U,V)))-V*Hc
Phi=12*Z**3-15*(A+B+Cc)*Z**2+20*(A*B+A*Cc+B*Cc)*Z-30*A*B*Cc
Pi=3*Z**2-5*(B+Cc)*Z+10*B*Cc
fact=A**4*B*Cc*(B-Cc)*(A-Cc)*Pi*Phi**2
q,r=divmod(F.n,fact)
assert r.is_zero() and set(q.to_dict())=={(0,0,0,0)} and q.leading_coefficient()
if direct:
    lead,fac=F.n.factor()
    assert lead and prod(p**m for p,m in fac)*lead==F.n
    assert any(m==2 and (p//Phi).degrees()==(0,0,0,0) for p,m in fac if not (p%Phi))
print("Exact original third-row signed comparison: only the guarded sextic Phi(z)^2 remains.")

