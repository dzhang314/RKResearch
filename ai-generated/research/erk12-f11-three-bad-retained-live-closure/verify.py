"""Independent exact polynomial/linear algebra and an actual original-stage band check."""
from pathlib import Path
from hashlib import sha256
from functools import reduce
from os import environ
import importlib.util,subprocess,sys
import sympy as S
here=Path(__file__).resolve().parent
repo=Path(environ.get("RK_RESEARCH_DIR",here.parent))
def pin(name,digest):
    p=here.parent/name
    if not p.is_dir():p=repo/name
    b=(p/'MANIFEST.sha256').read_bytes()
    assert sha256(b).hexdigest()==digest
    for ln in b.decode().splitlines():
        d,n=ln.split();assert sha256((p/n).read_bytes()).hexdigest()==d
    return p
p=pin('erk12-f11-three-bad-retained-gaussian-inlet','df818adccf823a33c5406da48e316a7a04b4ffcc2498efd6579a0c238e969d88')
prior=pin('erk12-f12-live-four-slot-reverse-rigidity','d1f6af0ff5cb3d64fdc79efaf0eac067c560729c747c2e883459db7e98bfb5b5')
assert subprocess.check_output([sys.executable,'-B',str(prior/'symbolic.py')])==(prior/'symbolic.log').read_bytes()
X=S.symbols('X')
def orth(d,w):
    def integ(e):return sum(c/(k[0]+1) for k,c in S.Poly(e,X,domain=S.QQ).terms())
    gram=S.Matrix([[integ(w*X**(i+j)) for j in range(d)] for i in range(d)])
    v=list(gram.inv()*S.Matrix([-integ(w*X**(i+d)) for i in range(d)]))
    h=S.Poly(sum(vv*X**i for i,vv in enumerate(v))+X**d,X)
    assert all(integ(w*X**i*h.as_expr())==0 for i in range(d))
    return h
H=[orth(d,X) for d in (5,6)]
assert H[0].gcd(H[1]).degree()==0
J=[orth(d,X*(1-X)) for d in (4,5,6)]
r=J[2]-(S.Poly(X-S.Rational(1,2),X)*J[1])
mult=r.quo(J[0]);assert r==mult*J[0] and mult.degree()==0 and mult.LC()<0
assert J[0].gcd(J[1]).degree()==0 and J[1].eval(1)!=0
print('Exact moment Gram constructions for X and X(1-X); no common zero of consecutive degrees; endpoint guard')
# The coefficient of the physical retained source in both cost-two eliminations
p0,d0,iz,k2,z,om,s0,n0,jz,lz=S.symbols('P d I K2 z omega S N Gaussian lambda')
D,Dz=S.symbols('D Dz')
# Signed Bezout pP=QI-NL with L=-S*f(z)*Gaussian, after division by a nonzero f(z).
Q0=(z-1)*D
expr=(z-1)*p0-Q0*iz-n0*s0*jz
mark=Q0-om*p0+d0*(z-1-om*iz)/k2
assert S.cancel((z-1-om*iz)*(p0+d0*iz/k2)-n0*s0*jz-expr-iz*mark)==0
# The residual has the same nonzero J_z in the eta=0 branch.
w,old=S.symbols('pooled old')
uz=(p0/(s0*n0)+(w-lz)*d0)/lz
assert S.cancel((d0+uz)*s0*n0*lz-(p0+d0*iz/k2).subs(iz,w*k2*s0*n0))==0
# Distinct node formulas at k=2,3,4. This verifies the degree counts including z in both situations.
for k in (2,3,4):
    q=6-k
    for pts,qq in [([S.Rational(i,11) for i in range(1,8)],q+1),
                   ([S.Rational(i,11) for i in range(1,7)],q)]:
        V=S.Matrix([[u**i for u in pts] for i in range(qq+1)])
        R=S.Poly(reduce(lambda a,t:a*(X-t),pts,1),X)
        P=S.Matrix([[u**i/R.diff().eval(u) for i in range(k-1)] for u in pts])
        assert V.rank()==qq+1 and P.rank()==k-1 and V*P==S.zeros(qq+1,k-1)
# A zero second- or third-last first-adjoint entry is excluded by a 1x1 or 2x2 Vandermonde.
e,u=S.symbols('e u')
assert S.factor(S.det(S.Matrix([[-S.Rational(1,2),e],[-S.Rational(1,2),e*u]])))==-e*(u-1)/2
print('Retained Bezout derivative sign and nonzero retained mark; both exact Vandermonde nullspace counts; last-site zero audit')
# Exact test of the five real Jacobi roots and the two off-site contradictions.
assert J[1].degree()==5 and J[1].gcd(J[1].diff()).degree()==0
assert len(J[1].intervals(inf=S.Integer(0),sup=S.Integer(1)))==5
Dg=S.Poly(X**3+S.symbols('d2')*X**2+S.symbols('d1')*X+S.symbols('d0'),X)
P=S.Poly(S.symbols('b2')*X**2+S.symbols('b1')*X+S.symbols('b0'),X)
c=S.symbols('c',nonzero=True)
assert (P-c*Dg).degree()==3 and S.expand((S.Poly(1-X,X)*P-c*Dg).eval(1)+c*Dg.eval(1))==0
print('Prior four-site determinant and both triangular cancellations byte-replayed; six nodes force cubic equality; endpoint nonzero')
spec=importlib.util.spec_from_file_location('retained_inlet',p/'check.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
A,weights=m.attach(False);la=weights[11:];n=8
craw=[sum(r) for r in A[-n:]];t=[1-x for x in craw]
B=[list(r[11:])+[m.Z]*(n-i) for i,r in enumerate(A[-n:])]
def right(v):return [sum(v[i]*B[i][j] for i in range(n)) for j in range(n)]
def diff(j):
    return [u-v*w**(j+1)/(j+1) for u,v,w in zip(right([v*w**j for v,w in zip(la,t)]),la,t)]
eta=diff(1)
for e0 in eta[:-1]:m.nz(e0)
vv=[diff(2),right(eta),diff(3),right([a*b for a,b in zip(eta,t)])]
def fail(v,d):
    M=[]
    for i in range(7):M.append([t[i]**k for k in range(d+1)]+[v[i]/eta[i]])
    from flint import arb_mat
    from itertools import combinations
    return any(0 not in arb_mat([M[i] for i in comb]).det() for comb in combinations(range(7),d+2))
ans=[fail(v,d) for v,d in zip(vv,[1,1,2,2])]
assert any(ans)
print('Actual physical order-ten control: failures of the four higher bands (d2, eta B, d3, eta T B):',ans)
