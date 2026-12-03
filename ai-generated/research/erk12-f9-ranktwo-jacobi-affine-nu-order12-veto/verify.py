"""Exact original rational head ranks and the guarded three-late elimination."""
from fractions import Fraction as F
from itertools import product
from math import prod
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import os,json
import sympy as s
root=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
base=root/"erk12-f9-two-independent-sixth-means"
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="1018331ba3581ae7481c5f5121867c5ea86a2a8bbe279b0d0fbdabd651b16278"
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,p=line.split();assert sha256((base/p).read_bytes()).hexdigest()==h
raw=json.loads((base/"literal.json").read_text())
A=[[F(x)for x in r]for r in raw["A"]]
D=[[F(x)for x in r]for r in raw["D"]]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
X=[sum(a)for a in A]
def hor(s,t):return sum(a*t**j for j,a in enumerate(s))
@lru_cache(None)
def size(t):return 1+sum(size(x)for x in t)
@lru_cache(None)
def phi(t):
    return [prod(size(u)*dot(a,phi(u)[:i])for u in t)for i,a in enumerate(A)]
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for x in grow(u):yield tuple(sorted(t[:i]+(x,)+t[i+1:]))
T=[[],[()]]
for n in range(2,12):T.append(sorted({u for t in T[-1]for u in grow(t)}))
assert [len(s)for s in T[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
def src(t,n=11):
    u=[-dot(a,phi(t))for a in D]+[F(0)]*(n-5)
    u[size(t)-1]+=1
    return u
ranks=[]
W=[]
for n in range(1,12):
    for t in T[n]:
        if any(size(u)>4 for u in t):continue
        f=src(t)
        assert all(not hor(f,x)for x in (F(0),F(1,2),F(1)))
        if any(f):W.append(f)
    if n>=6:ranks.append(s.polys.matrices.DomainMatrix.from_Matrix(s.Matrix(W)).rank())
assert ranks==[2,4,5,6,7,8]
assert s.Matrix([src(t,6)for t in T[6]]).rank()==2
assert all(any(3*dot(A[i],phi(t)[:i])!=X[i]**3 for t in T[3]) for i in range(2,7))
print("Original rank-two H6, literal rough cubic discrepancies, safe ranks 2/4/5/6/7/8")
a,c,d,t=s.symbols("a c d t")
k=a/(3*a-2*c)
n=lambda x:x*x*(3*a-2*x)/(2*a*t)
assert s.cancel(n(a)-a*a/(2*t))==0
A=(a-2*c)/(2*a*t);B=c/t
assert all(s.cancel(A*x*x+B*x-n(x))==0 for x in (a,c))
b=2*t*a/3
P=lambda x:x*x*((a+c)*x/3-a*c/2-x*x/4)
D0=t*a*(c-2*a)/3
dv=-t*a*a/2
uc=s.cancel(P(c)/n(c)+D0)
eta=dv+(d-a)*(uc-dv)/(c-a)
N0=A*d**3/3+B*d*d/2
N1=k*(d-a)+A*b+B*t
Q0=P(d);Q1=eta-D0
assert s.cancel(Q0*N1-N0*Q1+a*d*d*(d-a)*(d-c)**2/(4*(3*a-2*c)))==0
z=c*(2*c-a)/(3*a)
assert s.cancel(N1.subs(d,z))==0
assert s.cancel(Q1.subs(d,z)+c*t*(2*a-c)/6)==0
assert s.cancel(z.subs(c,2*a)-2*a)==0
print("Guarded third-latest cross-product factors exactly; dead-mass simultaneous case exhausted")
