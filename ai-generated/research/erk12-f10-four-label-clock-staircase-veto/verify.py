"""Clock-staircase and exact signed paired formula replay."""
from hashlib import sha256
from math import prod
from pathlib import Path
import os
import sympy as S

p=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(p.parent)))
for name,digest in (
    ("erk12-f10-eight-label-two-mean-veto",
     "f0ca19514e6a22ecaeae5d5bfa7fefe7922ec264578e0fe687e866227190d5cd"),
    ("erk12-f10-seven-label-single-hidden-veto",
     "34e5aee7bda1ee30b43bc501241505c979cfbdc025583f1f05c2d6a3b6fefcef"),
    ("erk12-f10-six-and-five-label-closures",
     "497a377d1ff8ce10f9900f65bdfa32d36eef3e2827120e29683a57d453964cd2"),
):
    d=repo/name
    if not d.exists():d=p.parent/name
    b=(d/"MANIFEST.sha256").read_bytes()
    assert sha256(b).hexdigest()==digest
    for q in b.decode().splitlines():
        h,n=q.split()
        assert sha256((d/n).read_bytes()).hexdigest()==h
print("Pinned exact normalized one-/two-hidden receiver and rank-pure triple dependencies")
u=S.symbols("u0:4"); d=S.symbols("d0:4")
V=S.Matrix(4,4,lambda i,j:d[i]*u[i]**j)
assert S.factor(V.det()-prod(d)*prod(u[j]-u[i]for i in range(4)for j in range(i+1,4)))==0
Q=S.Rational
x=S.Symbol("x")
cs=[S.S.Zero,Q(1,5),Q(2,5),Q(7,10)]
xs=[S.S.One,Q(1,8),cs[1],Q(3,8),cs[3],Q(1,8),Q(3,8),Q(5,8),Q(5,8)]
B=[[0],[1,5],[3,6],[7,8]]
U=S.Matrix(4,9,lambda i,j:S.Integer(j in B[i]))
N=U.nullspace()
assert len(N)==5 and all(v[0]==0 for v in N)
M=S.Matrix(9,9,lambda i,j:(-1)**(i+j)*(3*i+j+1)if j<i else 0)
K4=prod(x-c for c in cs)
H=[K4*(1+x),K4*x*x]
def evalv(p,clocks):
    return S.Matrix([p.subs(x,c)for c in clocks])
A=S.Matrix.hstack(*(evalv(f,[xs[max(b)]for b in B])for f in H))
assert A[1:,:].rank()==2
assert not any((U*M*v)[0]for v in N)
for f in H:
    jf=S.integrate(f,x)
    jf=jf-jf.subs(x,0)
    l=S.interpolate([(c,jf.subs(x,c))for c in cs],x)
    assert S.Poly(l,x).degree()<=3
    ef=evalv(f,xs)
    eta=M.T*ef-evalv(jf-l,xs)
    pool=evalv(f,[xs[max(b)]for b in B])
    for v in N:
        assert eta.dot(v)==pool.dot(U*M*v)
print("Clock-mark determinant and actual signed η restriction; origin zero and three-point rank two")
