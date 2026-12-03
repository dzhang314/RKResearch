#!/usr/bin/env python3
"""Exact original third-pure onset and its two exterior placements."""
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
e=a**3/6; V=c**3/6
def third(U):
    T=(b**3/6-U)/(a*(b-a)); de=b/2-a*T/b
    L=lambda r:fit(ts[:2],(3*a*U/2,U*(a+b)+b**3*(b-2*a)/12),r)
    H=lambda r:fit(ts[:2],(a*U/2,U*de+T*e),r)
    Y=solve(ts,(U*c*c/2,U*(c**3/3+V),U*c**4/4+V*L(c)))
    F=sum(y*d for y,d in zip(Y,(e,U,V)))-V*H(c)
    return F,Y,T,de,L,H
F=third(x)[0]
g0=Cc**3*(A-Cc)*(B**3-6*X)*(A*B**3-3*A*B**2*Cc+B**3*Cc+(12*A-18*B+12*Cc)*X)
def divcheck(f,g):
    q,r=divmod(f,g)
    assert r.is_zero() and set(q.to_dict())=={(0,0,0,0)} and q.leading_coefficient()
divcheck(F.n,g0)
U=-b*b*(a*b-3*a*c+b*c)/(6*(2*a-3*b+2*c))
F,Y,T,de,L,H0=third(U)
assert F==0
Y=tuple(t/U for t in Y); D=(e,U,V)
L4=lambda r:L(r)/U
H=lambda r:H0(r)/U
L5=lambda r:fit(ts,(9*a*a/5,(T*a**4+de*b**4-b**5/5)/U,(sum(t**4*w for t,w in zip(ts,Y))-c**5/5)/V),r)
K1=lambda r:fit(ts,(a*a/2,(T*a*e+de*b*U)/U,sum(t*w*d for t,w,d in zip(ts,Y,D))/V),r)
g3=solve(ts,(Rat(0),Rat(1),L4(x)))
Q=L5(x)-sum(t**4*w for w,t in zip(g3,ts))
E=K1(x)-x*H(x)-sum(w*d*(t-x) for w,d,t in zip(g3,D,ts))
assert Q.n.degrees()[3]==E.n.degrees()[3]==2 and Q.d.degrees()[3]==E.d.degrees()[3]==0
if not direct: R=Q.n.resultant(E.n,3)
else:
    def cf(f,n):
        return C.from_dict({(i,j,k,0):v for (i,j,k,u),v in f.to_dict().items() if u==n})
    zero=C.constant(0); f,g=[tuple(cf(h,i) for i in (2,1,0)) for h in (Q.n,E.n)]
    m=[f+(zero,),(zero,)+f,g+(zero,),(zero,)+g]
    R=sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2)) *
          prod(m[i][p[i]] for i in range(4)) for p in permutations(range(4)))
G=(B*(2*A-3*B+2*Cc)*(A*B-3*A*Cc+B*Cc)*(A*A*B-5*A*A*Cc+5*A*B*Cc-5*A*Cc**2+B*Cc**2))**2
divcheck(R,G)
S=ts+(x,)
g=solve(S,(Rat(0),Rat(1),L4(x),L5(x)))
m=solve(S,(x*x/2,x**3/3,x**4/4,x**5/5))
B0=sum((t-x)*w*d for t,w,d in zip(ts,m,D))
B1=sum((t-x)*w*d for t,w,d in zip(ts,g,D))-(K1(x)-x*H(x))
W=-B0/B1
M=tuple(u+W*v for u,v in zip(m,g))
F=sum(w*d for w,d in zip(M,D+(W,)))-W*H(x)
G=(Cc-X)*B*(B-X)*(A-X)*(A+Cc)*(A*B*Cc+A*B*X-4*A*Cc*X+B*Cc*X)**2*X**3
divcheck(F.n,G)
print("Exact third pure: protected second ratio, before-copy quadratic norm, and after-copy linear clock factor.")

