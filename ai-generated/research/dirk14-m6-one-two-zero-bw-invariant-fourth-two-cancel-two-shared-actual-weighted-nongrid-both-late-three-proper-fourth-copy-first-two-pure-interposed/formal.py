#!/usr/bin/env python3
"""Exact characteristic-zero first-two-pure fourth-row contact."""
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
exec(data.split('\nP=Rat(1);')[0].replace('("a","b","x","u")','("a","b","c","z")'))
assert direct==direct0
A,B,Cc,Z=C.gens()
a,b,c,z=map(Rat,(A,B,Cc,Z)); ns=(a,b,c); T=ns+(z,)

def solve(ts,rhs):
    if not direct:return row(ts,rhs)
    m=len(ts); mat=[[t**i for t in ts]+[rhs[i-1]] for i in range(1,m+1)]
    for i in range(m):
        u=1/mat[i][i]; mat[i]=[x*u for x in mat[i]]
        for j in range(m):
            if j==i:continue
            u=mat[j][i]; mat[j]=[x-u*y for x,y in zip(mat[j],mat[i])]
    return tuple(r[-1] for r in mat)

def fit2(ts,vs,t):
    if not direct:return fit(ts,vs,t)
    dd=list(vs)
    for i in range(1,len(ts)):
        for j in range(len(ts)-1,i-1,-1):dd[j]=(dd[j]-dd[j-1])/(ts[j]-ts[j-i])
    p=dd[-1]
    for i in range(len(ts)-2,-1,-1):p=p*(t-ts[i])+dd[i]
    return p

e,U=a**3/6,b**3/6
g3=solve(ns,(Rat(0),Rat(1),3*c/2))
V=c**3/6-c/(4*g3[-1])
D=(e,U,V)
Y=solve(ns,(c*c/2,c**3/3+V,c**4/4+V*3*c/2))
assert Y[-1]==c/4 and sum(t*d for t,d in zip(Y,D))==V*c/2
L5=lambda x:fit2(ns,(9*a*a/5,9*b*b/5,(sum(t**4*w for t,w in zip(ns,Y))-c**5/5)/V),x)
K1=lambda x:fit2(ns,(a*a/2,b*b/2,sum(t*w*d for t,w,d in zip(ns,Y,D))/V),x)
m=solve(T,(z*z/2,z**3/3,z**4/4,z**5/5))
g=solve(T,(Rat(0),Rat(1),3*z/2,L5(z)))
B0=sum(d*(t-z)*w for d,t,w in zip(D,ns,m))
B1=sum(d*(t-z)*w for d,t,w in zip(D,ns,g))-(K1(z)-z*z/2)
W=-B0/B1
M=tuple(w+W*t for w,t in zip(m,g))
F=sum(w*d for w,d in zip(M,D+(W,)))-W*z/2
S=A*B*Cc-4*A*B*Z+A*Cc*Z+B*Cc*Z
G=Cc*(Cc-Z)*(B-Z)*(A-Z)*(A+B)*S**2*Z**3
q,r=divmod(F.n,G)
assert r.is_zero() and set(q.to_dict())=={(0,0,0,0)} and q.leading_coefficient()
if direct:
    lead,fac=F.n.factor()
    assert lead and prod(p**k for p,k in fac)*lead==F.n
    assert any(k==2 and (p//S).degrees()==(0,0,0,0) for p,k in fac if not(p%S))
print('Exact pure second/active third: actual fourth signed numerator has only the guarded squared linear clock factor.')

