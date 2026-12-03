"""Exact independent two-dead transport and Bezout checks."""
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from os import environ
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent

def pin(name,digest):
    p=here.parent/name
    if not p.exists():
        p=Path(environ["RK_RESEARCH_DIR"])/name
    a=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(a).hexdigest()==digest
    for line in a.decode().splitlines():
        h,n=line.split()
        assert sha256((p/n).read_bytes()).hexdigest()==h
    return p

p=pin("erk12-f11-five-eval-one-dead-order12-veto",
      (here/"prior.sha256").read_text().strip())
pin("erk12-f11-five-eval-distinct-live-order12-veto",
    (p/"prior.sha256").read_text().strip())

X,Y=S.symbols("X Y")
M=S.symbols("m0:7")
n=S.symbols("n0:6")+(S.Integer(1),)
N=sum(c*X**i for i,c in enumerate(n))
for j in (0,1):
    q=3+j
    c=S.symbols("q0:"+str(q+1))
    Q=sum(v*X**i for i,v in enumerate(c))
    A=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),X,Y)
    Phi=S.Poly(sum(v*M[i]*Y**k for (i,k),v in A.terms()),Y)
    assert Phi.degree()<=5
    moment=lambda k:sum(v*M[i+k] for i,v in enumerate(c))
    total=sum(v*w for v,w in zip(n,M,strict=True))
    assert S.expand(Phi.nth(q)-sum(n[i]*moment(i-q-1)
                                  for i in range(q+1,7)))==0
    assert S.expand(Phi.nth(q-1)-sum(n[i]*moment(i-q)
                                    for i in range(q,7))+c[q]*total)==0
    assert q-1>1+j and n[6]==1
    print(f"j={j}: the original K5*N6 moment removes the correction; coefficients recover {2-j} and {3-j}")

nodes=tuple(map(F,("-2/3","-1/3","1/6","2/7","7/11","1")))
dead=tuple(map(F,("13/17","-9/17")))
s=F(2,5)
nod=lambda t:prod(t-u for u in nodes)
L=lambda t:prod(t-z for z in dead)
ld=[prod(z-w for w in dead if w!=z) for z in dead]
d=[prod(t-u for u in nodes if u!=t) for t in nodes]
allnodes=nodes+dead
for U in ((),dead[:1],dead[1:],dead):
    Q=lambda t:(t*t-F(3,4)*t+F(7,5))*prod(t-z for z in U)
    m=[Q(x)/(L(x)*v) for x,v in zip(nodes,d,strict=True)]
    dm=[Q(z)/(v*nod(z)) for z,v in zip(dead,ld,strict=True)]
    mall=m+dm
    for k in (0,1):
        assert sum(v*x**k for v,x in zip(mall,allnodes,strict=True))==0
    for k,z in enumerate(dead):
        original=-sum(v*prod(x-w for w in dead if w!=z)/ld[k]
                      for v,x in zip(m,nodes,strict=True))
        assert original==dm[k]
        if z in U:
            assert not dm[k]
    r=lambda x:(L(s)-L(x))/(L(s)*(x-s))
    assert all(r(z)==1/(z-s) for z in dead)
    assert sum(v*r(x) for v,x in zip(mall,allnodes,strict=True))==0
    assert sum(v/(x-s) for v,x in zip(mall,allnodes,strict=True))==-Q(s)/(L(s)*nod(s))
print("both original dead products and full zero-mark read pass, including either or both vanished products")

h=S.symbols("h0:6")
r=S.symbols("r")
H=sum(v*X**i for i,v in enumerate(h))
F=(X-r)*H-h[5]*N
assert S.Poly(F,X).degree()<=5
assert S.expand(F.subs(X,r)+h[5]*N.subs(X,r))==0
print("inactive-site original polynomial evaluation and degree-five uniqueness pass")
