"""Original high test for the strict six-gate third-sensor mesh."""
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
import os
import sys

from flint import arb, arb_mat
import sympy as S

base = Path(os.environ.get("RK_FULL_SIX_PACKET", str(Path(__file__).resolve().parent.parent / "erk12-f8-clean-three-between-full-six")))
assert sha256((base / "MANIFEST.sha256").read_bytes()).hexdigest() == "7ea84083ec9c40e1641e03b318c1e7b27d7ec3634678a81bfeddfcde83990ad2"
for row in (base / "MANIFEST.sha256").read_text().splitlines():
    d, name = row.split()
    assert sha256((base / name).read_bytes()).hexdigest() == d
sys.path.insert(0, str(base))
import physical
from live import aQ, d, nd as poly, J, ev, o, z
from physical import solve

Y = d["full"]
g, lam, Qd = [], [], []
for i, y in enumerate(Y):
    others = [q for j, q in enumerate(Y) if i != j]
    Qd.append(prod(y-q for q in others))
    co = J(poly([z, o, *others]))
    g.append(co)
    lam.append(co/(y*(y-1)*Qd[-1]))
assert all(0 not in v for v in (*g, *lam, *Qd, *Y))
R = [1/a for a in g]
mat = [[sum(v**(i+j)*a/(v*d) for v, a, d in zip(Y,R,Qd)) for j in range(3)] for i in range(3)]
assert 0 not in arb_mat(mat).det()
W2 = solve(mat, [o]*3)
w = [ev(W2,y)/(y*d) for y,d in zip(Y,Qd)]
for j in range(1,6):
    assert 0 in sum(v*y**j for v,y in zip(w,Y))
for j in range(3):
    assert 0 in sum(v*r*y**j for v,r,y in zip(w,R,Y))-1
shape = [v/b for v,b in zip(w,lam)]
assert all(0 not in shape[i] for i in range(5,8))
print("three candidate final physical columns have live Jacobi-evaluation endpoint ratios")

X = [1-y for y in Y]
def gs(x):
    return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def QH(x):
    return [x**(j+3)/(j+3)-x**(j+2)/(j+2)+x*gs(x)/((j+2)*(j+3)) for j in range(4)]
Xsym = S.symbols("X")
assert gs(Xsym).subs(Xsym,1)==1
for j in range(5):
    assert S.integrate(Xsym*(1-Xsym)*gs(Xsym)*Xsym**j,(Xsym,0,1))==0
# Original guarded F8 contact, not an altered polynomial family.
b = S.symbols("b")
a = (24-45*b+20*b*b)/(30*(1-b)**2)
v = 2*a/b
om = v**3*(3*v*v-15*v+20)/16
P = [S.cancel(a*(a-1)*a**j-om*b*(b-1)*b**j) for j in range(4)]
parts = [S.fraction(f) for f in P]
den = S.lcm_list([d for _,d in parts])
num = [S.cancel(f*den) for f in P]
common = S.gcd_list(num)
assert S.cancel(common-(30*(1-b)**2)**3*a*(a-1)*(a-b)) == 0
assert all(f.degree()==1 and (f.eval(0)==0 or f.eval(1)==0) for f,_ in S.factor_list(S.Poly(den,b))[1])
assert S.gcd(S.Poly(den,b), S.Poly(common,b)).degree()==0
polyC = [S.Poly(S.cancel(f/common),b) for f in num]
assert [f.degree() for f in polyC]==[7,7,8,9]
cc = [[aQ(str(f.nth(j))) for j in range(10)] for f in polyC]
print("original forward contact guard division: only forbidden a=0, a=1, a=b and b=0,1")

def syl(f,g):
    n,m=len(f)-1,len(g)-1
    def row(F,k):
        return [arb(0)]*k+list(reversed(F))+[arb(0)]*(n+m-k-len(F))
    return arb_mat([row(f,k) for k in range(m)]+[row(g,k) for k in range(n)])

signs=[]
for i,j in permutations(range(5,8),2):
    V=[a-shape[i]/shape[j]*b for a,b in zip(QH(X[i]),QH(X[j]))]
    V0=[V[k+1]-X[j]*V[k] for k in range(3)]
    k=max(range(3), key=lambda k: float(abs(V0[k].mid())))
    assert 0 not in V0[k]
    p=[]
    for h in range(3):
        if h==k:continue
        q=[V0[k]*(x1-X[j]*x0)-V0[h]*(v1-X[j]*v0)
           for v0,v1,x0,x1 in zip(cc[k],cc[k+1],cc[h],cc[h+1])]
        while q[-1].is_zero():q.pop()
        assert 0 not in q[-1]
        p.append(q)
    assert [len(q)-1 for q in p]==[8,9]
    d=syl(*p).det()
    assert 0 not in d
    sign=1 if d>0 else -1
    signs.append(sign)
    print("true penultimate/last",i,j,"degree",len(p[0])-1,len(p[1])-1,"guarded Sylvester sign",sign)
assert signs==[1,-1,1,1,1,-1]
print("all six actual late pairs excluded on the strict full-six root",signs)

# Stronger contact-free veto: use the actual shared r column via its old cardinal.
rsgn=[]
for r,j,l in permutations(range(5,8),3):
    def V(i):
        return [a-shape[i]/shape[l]*b for a,b in zip(QH(X[i]),QH(X[l]))]
    def v2(u):
        j0,l0=X[j],X[l]
        return [u[k+2]-(j0+l0)*u[k+1]+j0*l0*u[k] for k in range(2)]
    rows=[v2(V(j)),v2(V(r))]
    determinant=arb_mat(rows).det()
    assert 0 not in determinant
    sign=1 if determinant>0 else -1
    rsgn.append(sign)
    print("actual shared/penultimate/last",r,j,l,"contact-free determinant sign",sign)
assert rsgn==[-1,1,-1,-1,1,1]
print("all six actual shared r three-column ranks also fail",rsgn)
