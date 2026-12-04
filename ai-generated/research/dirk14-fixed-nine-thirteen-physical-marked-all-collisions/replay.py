"""Exact-interval certificates for thirteen physical nonzero b_i f_i.
The algebraic inlet is the only numerical input. No late tableau is used."""
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
import hashlib,os
def packet(name,digest):
 d=Path(__file__).resolve().parent.parent/name
 if not d.exists():d=Path(os.environ['RK_RESEARCH_DIR'])/name
 rows=(d/'SHA256SUMS').read_bytes();assert hashlib.sha256(rows).hexdigest()==digest
 for line in rows.decode().splitlines():
  h,k=line.split();assert hashlib.sha256((d/k).read_bytes()).hexdigest()==h
 return d
packet('dirk14-fixed-nine-twelve-physical-marked-all-collisions','c70c28f311b4dceaf176be827eda97a790b282de7cc31dcdfd80720285a027d3')
packet('dirk14-fixed-nine-all-eleven-distinct-physical-marked','53e54b091dc5693748d3ffbb46c979d048f2794235889945fc04daa1aa4b8204')
d=packet('dirk14-eleven-active-rough-weight-physical-order-eleven','80d581c8d97b1b9a206331f5514ca1d437134b5f5144fd6e65f2650dda5defed')
sp=spec_from_file_location('original9',d/'geometry.py');g=module_from_spec(sp);sp.loader.exec_module(g)
X,s,O,Z,A,M,P,I=g.X,g.s,g.O,g.Z,g.A,g.M,g.P,g.I
mu=[I(X*(X-s)*X**j)for j in range(12)]
H6=M([mu[i:i+6]for i in range(6)]);g.nz(H6.det())
J=P(g.sole(H6,[-x for x in mu[6:]])+[O])
rt=[g.near(J,t,.00001,140)for t in (.063258,.201377,.389987,.596471,.785166,.990418)]
for i,t in enumerate(rt):
 for z in rt[:i]:g.nz(t-z)
for aux,k,lo,count in ((P([O]),5,'6.99e-12',60),(X,4,'2.88e-13',150),(X-s,4,'2.29e-11',150)):
 out=[]
 for cut in combinations(rt,k):
  U=aux*g.hull(cut)
  for ids in combinations(g.ids,3):
   out.append(abs(M([[g.f0[i],g.c0[i]*g.f0[i],U(g.c0[i])]for i in ids]).det()))
 assert len(out)==count and all(v>A(lo)for v in out)
# Signed-orthogonal three-space, formed by solving its original five moment equations.
H5=M([mu[i:i+5]for i in range(5)]);g.nz(H5.det())
E=[X**k-P(g.sole(H5,mu[k:k+5]))for k in (5,6,7)]
for F in E:
 for j in range(5):assert 0 in I(X*(X-s)*F*X**j)
def at(F,shift):
 return P(g.sole(g.vand(g.xr,5),[shift(x)*F(x)/g.nz(g.f0[i])for i,x in zip(g.ids,g.xr)]))
def minors(F,S,n):
 cols=[F,X*F]+[-S*X**j for j in range(n+1)]
 mat=[[col[j]for col in cols]for j in range(9)]
 return [M([mat[j]for j in rows]).det()for rows in combinations(range(9),len(cols))]
def check(M0,lo,hi):
 assert A(lo)<M0.det()<A(hi)
 # A second (inverse residual) nonsingularity check on the same real interval matrix.
 inv=M([[v.mid()for v in row]for row in M0.tolist()]).inv()
 er=M([[int(i==j)for i in range(M0.nrows())]for j in range(M0.ncols())])-inv*M0
 assert max(sum((abs(v)for v in row),Z)for row in er.tolist())<A('1e-70')
R=[at(F,P([O]))for F in E];g.nz(R[2][4])
F=[E[j]-E[2]*(R[j][4]/R[2][4])for j in (0,1)]
qq=[at(v,P([O]))for v in F]
for q in qq:assert 0 in q[4]
S=[P(q.coeffs()[:4])for q in qq]
B=M([minors(F[0]+a*F[1],S[0]+a*S[1],5)for a in range(-4,5)])
check(B,'-2.785e-42','-2.784e-42')
S=[at(v,X)for v in E]
T=M([minors(E[0]+(i-2)*E[1]+(j-2)*E[2],S[0]+(i-2)*S[1]+(j-2)*S[2],4)for i in range(8)for j in range(8-i)])
check(T,'1.643e34','1.645e34')
# Small label ordinary scalar quadratures, using every possible eligible old-site subset.
nodes=[g.c0[k]for k in (0,5,1,2,6,7,8)]
old=[3,1,4,5,6]
checks=set();heavy=0
for d in range(1,6):
 for a in (0,1,2):
  for r in range(6):
   if r+int(a>0)>d or r+a<2:continue
   for subset in combinations(old,r):
    active=set(subset)
    if a:active.add(2)
    if d<=4:
     K={0,1,*active};free=d-2+a-int(a>0)
     if free<0:continue
     assert len(K)+2*free<=13;checks.add((tuple(sorted(K)),free))
    elif a<=1 and r+a==5:
     assert len(active)==5
     for on in combinations(active,3):
      K={0,1,*on};checks.add((tuple(sorted(K)),3));heavy+=1
for K,k in sorted(checks):
 B=g.hull([nodes[j]for j in K]);v=[I(B*X**i)for i in range(2*k+1)]
 assert abs(M([v[i:i+k+1]for i in range(k+1)]).det())>A('4.32e-23')
assert len(checks)==95 and heavy==60
print('All 60 quintic and 150+150 anchored quartic-divisor interpolation minors exclude a fit by a linear denominator at any three specified old sites.')
print('Five original values: nine binary degree-eight maximal minors are independent, determinant in (-2.785e-42,-2.784e-42); thirty-six ternary degree-seven maximal minors are independent, determinant in (1.643e34,1.645e34). Both inverse residuals are below 1e-70.')
print('All 95 small-label scalar Hankel determinants have magnitude greater than 4.32e-23; all 60 three-productive-triple configurations were included before deduplication.')
print('No order-fourteen completion of the nine fixed rows has exactly thirteen individually nonzero b_i f_i, with or without coincident clocks. This is not an unrestricted stage bound.')
