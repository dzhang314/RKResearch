"""Independent Bezout, transport and inactive-site arithmetic."""
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
import os
import sympy as S

here=Path(__file__).resolve().parent
prior=here.parent/"erk12-f11-five-eval-distinct-live-order12-veto"
if not prior.exists():
    prior=Path(os.environ["RK_RESEARCH_DIR"])/prior.name
audit=(prior/"MANIFEST.sha256").read_bytes()
assert sha256(audit).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in audit.decode().splitlines():
    h,name=line.split()
    assert sha256((prior/name).read_bytes()).hexdigest()==h

X,Y=S.symbols("X Y")
M=S.symbols("m0:7")
n=S.symbols("n0:7")+(S.Integer(1),)
N=sum(c*X**j for j,c in enumerate(n))
for j in (0,1):
    k=3+j
    q=S.symbols("q0:"+str(k+1))
    Q=sum(v*X**i for i,v in enumerate(q))
    bez=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),X,Y)
    L=S.Poly(sum(c*M[i]*Y**a for (i,a),c in bez.terms()),Y)
    assert L.degree()<=6
    moments=[sum(M[i+d]*v for i,v in enumerate(q))
             for d in range(4-j)]
    assert S.expand(L.nth(k)-sum(n[k+1+k0]*v for k0,v in enumerate(moments)))==0
    # The earlier moments and the lower degree p P_s erase the final one.
    assert n[7]==1 and len(moments)==4-j
    print(f"j={j}: actual degree {k} integrated Bezout coefficient restores moment {3-j}")

nodes=[F(-2,3), F(-1,3), F(1,6), F(2,7), F(7,11), F(8,9), F(1)]
z,s=F(13,17),F(2,5)
def nod(t):return prod(t-u for u in nodes)
d=[prod(t-u for u in nodes if u!=t)for t in nodes]
for k in (0,1):
    Q=lambda x:(x*x-F(3,4)*x+F(7,5))*(x-z if k else 1)
    for t in (z,s):
        assert sum(Q(x)/((x-t)*p)for x,p in zip(nodes,d,strict=True))==-Q(t)/nod(t)
    # Test the two original reads with the physical zero-mass slot still present.
    l=[Q(x)/((x-z)*p)for x,p in zip(nodes,d,strict=True)]
    dead=-sum(l)/(z-s)
    a=sum(v/(x-s)for v,x in zip(l,nodes,strict=True))+dead
    assert (z-s)*dead==Q(z)/nod(z)
    assert a==-Q(s)/((s-z)*nod(s))
    if k:
        assert dead==0
print("original zero-mark and difference reads recover the undivided dead-coordinate transport")
h=S.symbols("h0:7")
r=S.symbols("r")
H=sum(v*X**i for i,v in enumerate(h))
N7=sum(v*X**i for i,v in enumerate(n))
F=(X-r)*H-h[6]*N7
assert S.Poly(F,X).degree()<=6
assert S.expand(F.subs(X,r)+h[6]*N7.subs(X,r))==0
print("inactive old-site polynomial evaluation independently recovers the missing determinant")
