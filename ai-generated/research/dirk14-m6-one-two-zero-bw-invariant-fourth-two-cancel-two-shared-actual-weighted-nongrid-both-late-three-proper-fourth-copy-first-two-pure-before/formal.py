#!/usr/bin/env python3
"""Exact two-degree-four contacts before a fourth signed copy, pure second."""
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
exec(data.split('\nP=Rat(1);')[0].replace('("a","b","x","u")','("a","b","c","x")'))
assert direct==direct0
A,B,Cc,X=C.gens()
a,b,c,x=map(Rat,(A,B,Cc,X)); ts=(a,b,c)

def solve(ts,rhs):
    if not direct:return row(ts,rhs)
    n=len(ts); mat=[[t**i for t in ts]+[rhs[i-1]] for i in range(1,n+1)]
    for i in range(n):
        u=1/mat[i][i]; mat[i]=[a*u for a in mat[i]]
        for j in range(n):
            if j==i:continue
            u=mat[j][i]; mat[j]=[a-u*b for a,b in zip(mat[j],mat[i])]
    return tuple(r[-1] for r in mat)
g=lambda y:solve(ts,(Rat(0),Rat(1),3*y/2))
e,U=a**3/6,b**3/6
V=c**3/6-c/(4*g(c)[-1]); D=(e,U,V)
Y=solve(ts,(c*c/2,c**3/3+V,c**4/4+V*3*c/2))
L5=fit(ts,(9*a*a/5,9*b*b/5,(sum(t**4*w for t,w in zip(ts,Y))-c**5/5)/V),x)
K1=fit(ts,(a*a/2,b*b/2,sum(t*w*d for t,w,d in zip(ts,Y,D))/V),x)
Q=L5-sum(t**4*v for t,v in zip(ts,g(x)))
E=K1-x*x/2-sum(d*(t-x)*v for d,t,v in zip(D,ts,g(x)))
assert Q.n.degrees()[3]==E.n.degrees()[3]==2 and Q.d.degrees()[3]==E.d.degrees()[3]==0
if not direct: R=Q.n.resultant(E.n,3)
else:
    def cf(f,n):
        return C.from_dict({(i,j,k,0):v for (i,j,k,u),v in f.to_dict().items() if u==n})
    z=C.constant(0); f,g=[tuple(cf(h,i) for i in (2,1,0)) for h in (Q.n,E.n)]
    m=[f+(z,),(z,)+f,g+(z,),(z,)+g]
    R=sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2)) *
          prod(m[i][p[i]] for i in range(4)) for p in permutations(range(4)))
G=(Cc*(2*A+2*B-3*Cc)*(3*A*B-A*Cc-B*Cc)*(5*A*B*(A+B)-Cc*((A+B)**2+3*A*B)))**2
q,r=divmod(R,G)
assert r.is_zero() and set(q.to_dict())=={(0,0,0,0)} and q.leading_coefficient()
print('Exact padded (2,2) determinant factors into the four guarded squared proper-clock factors.')

