"""Exact determinant factorization and real isolation of both guarded embeddings."""
import sympy as S
from build import K,old,sig,mu
from fractions import Fraction as Q
t,x=S.symbols("t x")
p=48*t**6-600*t**5+3115*t**4-8490*t**3+12650*t*t-9600*t+2800
V=12*t*t-45*t+40
U=3*t*t-15*t+20
W=12*t**3-75*t*t+160*t-120
a=V/(15*(t-2)**2); b=2/t; v=t*a; w=v**3*(3*v*v-15*v+20)/16
L=lambda f:S.cancel(f.subs(x,a)-w*f.subs(x,b))
g=[L(S.diff(x**(j+2)*(x-1)**2,x))for j in range(3)]
det=(t-1)*U**3*V**4*W**2*p/(64072265625*t*t*(t-2)**19)
assert S.cancel(g[1]**2-g[0]*g[2]-det)==0
assert S.discriminant(U,t)<0 and S.cancel(v-2-W/(15*(t-2)**2))==0
def ev1(q):return sum(map(Q,q))
assert ev1(old["pivots"][2][0])==0 and ev1(old["pivots"][2][1])!=0
assert sum(not ev1(b)for R in (old["A"],old["Pi"])for row in R for a,b in row)==24
P=S.Poly(p,t)
assert P.is_irreducible and P.count_roots(-S.oo,S.oo)==2
boxes=[(Q("0.72681814140418670897498415717432"),Q("0.72681814140418670897498415717433")),
       (Q("2.32880475896833447745421470406303"),Q("2.32880475896833447745421470406304"))]
def interval(k,a,b):
    lo=hi=Q(0)
    for u in reversed(k.pack()):
        z=[lo*a,lo*b,hi*a,hi*b]
        lo=min(z)+Q(u);hi=max(z)+Q(u)
    return lo,hi
ranges=[(Q("3.2041"),Q("3.2042"),Q("24.7884"),Q("24.7885")),
        (Q("0.3120"),Q("0.3122"),Q("0.0403"),Q("0.0404"))]
for (a,b),(l,h,k,v) in zip(boxes,ranges,strict=True):
    assert P.count_roots(S.Rational(a),S.Rational(b))==1
    assert P.eval(a)*P.eval(b)<0
    x0,x1=interval(sig,a,b); assert l<x0<=x1<h
    x0,x1=interval(mu,a,b); assert k<x0<=x1<v
print("Exact mean determinant factorization; all other factors guarded out; two disjoint sextic real brackets and both mean/clock signs")
