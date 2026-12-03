from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sympy as S
from flint import nmod_poly

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-lobatto-five-label-triple"/"replay.py"
assert sha256(base.read_bytes()).hexdigest()=="127916be0503d46427cc522c9eccc4c197d833881d6ab0212e75689caadc24d4"
with redirect_stdout(StringIO()):
    F=run_path(str(base))
bb,det,integ,hull=[F[k]for k in ("bb","det","integ","hull")]
for k,B in enumerate(F["BRANCHES"],1):
    MR=B["MR"]
    for J in combinations(range(3),2):
        assert abs(det([[MR[i][j]for j in J]for i in (0,1)])).lower()>bb("2e-10")
    H=det(MR[:2]+[B["Mh"]])
    assert 0 not in H
    assert all(W>0 for W in B["W"])
    print(f"Seed {k}: live original two-test minors on every pair of off labels, and full off difference rank three.")
Q5=hull(F["BRANCHES"][0]["Xn"])
p,r=F["p0"],F["r0"]
assert 0 not in integ(Q5,p) and 0 not in integ(Q5,r)
print("Both fixed literal degree-five pooled hull primitives are strictly nonzero.")

p=1237
X=S.Symbol("X")
R=[184,435,507,731,803,1054]
poly=S.Poly(S.jacobi(6,1,1,2*X-1),X).monic()
assert S.isprime(p) and set(R).isdisjoint({0,1}) and len(set(R))==6
assert all(S.denom(c)%p!=0 for c in poly.all_coeffs())
p0=S.Poly(sum((int(c.p)*pow(int(c.q),-1,p)%p)*X**j
              for j,c in enumerate(reversed(poly.all_coeffs()))),X,modulus=p)
assert p0==S.Poly(S.prod(X-r for r in R),X,modulus=p)
n=0
for y in R:
    for S0 in combinations([z for z in R if z!=y],3):
        P=nmod_poly([0,1],p)*nmod_poly([-y,1],p)
        for z in S0:P*=nmod_poly([-z,1],p)
        assert P.degree()==5
        val=sum(int(a)*pow(y,j+1,p)*pow(j+1,-1,p)
                for j,a in enumerate(P.coeffs()))%p
        assert val!=0
        n+=1
assert n==60
print("All 60 ordered-receiver Lobatto four-proper new hulls have a nonzero primitive by exact split-place transfer.")
