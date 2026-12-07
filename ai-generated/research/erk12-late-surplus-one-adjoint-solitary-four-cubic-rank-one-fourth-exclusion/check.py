"""Exact dirty coefficients, repeat-1 marker rank, and clean fifth-only resultant."""
from pathlib import Path
from itertools import permutations
import contextlib
import io
import runpy
import sympy as s
from flint import nmod_poly as Mod
base=Path(__file__).resolve().parent.parent
prev=base/"erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-next-profile"/"check.py"
with contextlib.redirect_stdout(io.StringIO()):
 d=runpy.run_path(str(prev))
X,Y,v,k,x,J,Q,IQ,B,Gt,E0,E2,linear,simp,guard,uy=[d[n] for n in ("X","Y","v","k","x","J","Q","IQ","B","Gt","E0","E2","linear","simp","guard","uy")]
LQ=IQ-(X-x)*(X-2)*v+4*k/5
E3=linear((X-Y)*LQ+Gt*IQ.subs(X,Y)/B.subs(X,Y))
gp=s.Poly(guard,Y,domain=s.QQ).sqf_part()
for a in E3:
 den=s.Poly(a.as_numer_denom()[1],Y,domain=s.QQ).sqf_part()
 assert den.gcd(gp).degree()==den.degree()
rr=[[simp(a.subs(X,1)) for a in E] for E in (E0,E2,E3)]
assert all(s.cancel(r[0]*s.Rational(-1,4)+r[1]*J.subs(X,1)+r[2])==0 for r in rr)
assert s.Poly(s.gcd_list([r[1].as_numer_denom()[0] for r in rr]),Y).degree()==0
print("At a changed dirty label 1, the three genuine k-coefficient numerators have gcd one.")
gp2=s.Poly(s.cancel(guard*X*(X-1)*(X-2)*(X-Y)*(3*Y**2-15*Y+20)*(X-x)),X,Y,domain=s.QQ)
def sat(f,g):
 while True:
  assert not f.is_zero
  h=f.gcd(g)
  if h.total_degree()==0:return f
  f=f.exquo(h)
ms=[sat(s.Poly(E[1].as_numer_denom()[0],X,Y,domain=s.QQ),gp2) for E in (E0,E2,E3)]
assert [m.degree_list() for m in ms]==[(1,17),(1,9),(1,17)]
res=[s.resultant(ms[0].as_expr(),a.as_expr(),X) for a in ms[1:]]
f=sat(s.Poly(s.gcd_list(res),Y,domain=s.QQ),s.Poly(guard,Y,domain=s.QQ))
assert f.degree()==10 and f.count_roots(-s.oo,s.oo)==0
print("New dirty fifth-only label: two exact saturated resultants have a degree-10 gcd with no real roots.")
det=simp(rr[0][0]*rr[1][1]-rr[0][1]*rr[1][0])
q14=sat(s.Poly(det.as_numer_denom()[0],Y,domain=s.QQ),s.Poly(guard,Y,domain=s.QQ)).clear_denoms()[1].primitive()[1]
assert q14.degree()==14 and abs(q14.LC())==144 and q14.count_roots(-s.oo,s.oo)==2
print("Extra clean profile at 1 requires the degree-14 determinant candidate with two real roots.")
# The universal state-law marker replay constructs exact polynomial numerators, not a pickle.
with contextlib.redirect_stdout(io.StringIO()):
 univ=runpy.run_path(str(base/"erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-nonfixed-exclusion"/"check.py"))
g=univ["G"];C1,C0=univ["C1"],univ["C0"];R=univ["R"]
mp,md=univ["files"]["marker"]
known=(X-2)*X**2*(X-Y)*((3*Y**2-15*Y+20)*X-Y*(Y-2)*(2*Y-5))*(Y**2-10*Y+20)
GL=s.Poly(s.cancel(g.as_numer_denom()[0]/known),X,Y,domain=s.QQ)
assert GL.degree_list()==(1,14)
GG1=s.Poly(GL.as_expr(),X).nth(1);GG0=s.Poly(GL.as_expr(),X).nth(0)
P=s.Poly(GG0*C1-GG1*C0,Y,R,domain=s.QQ)
assert P.degree_list()==(41,2)
print("The exact g=0 factor gives a raw affine fifth-label equation of bidegree (1,14); eliminating with the primitive equation gives bidegree (41,2).")
for p in (1321,10000019):
 assert s.isprime(p)
 t=Mod([0,1],p);one=Mod([1],p);zero=Mod([0],p);iv=lambda n:pow(int(n)%p,-1,p)
 fx=132*t**5-330*t**4+300*t**3-120*t*t+20*t-1;nodes=sorted(int(a) for a,m in fx.roots() if m==1)
 assert fx.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes
 def py(f):return Mod([int(s.numer(c))*iv(s.denom(c))%p for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
 f=py(q14.as_expr());assert f.degree()==14
 def inv(z):
  if not isinstance(z,Mod):z=one*int(z)
  h,a,_=z.xgcd(f);assert h==one and (a*z)%f==one
  return a%f
 def rat(z):
  a,b=s.cancel(z).as_numer_denom();return py(a)*inv(py(b))%f
 xx=rat(x);uu=rat(uy)
 JJ=lambda z:(z**3*(3*z*z-15*z+20)*iv(48))%f
 FF=lambda z:(z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1))%f
 rows=[[rat(a) for a in R[:2]] for R in rr[:2]]
 for w in nodes:
  sc=w*inv(t)%f;de=FF(2*sc)*inv(JJ(2*one))%f;dx=FF(xx*sc)*inv(JJ(xx))%f
  dm1=(de-(dx-de)*inv(xx-2))%f
  Am1=(4*(FF(sc)-JJ(one)*dm1))%f
  h=f
  for a,b in rows:h=h.gcd(a*dm1+b*Am1)
  assert h==one
 print(f"{p}: all 5 anchors have unit coefficient/marker denominators and full difference rank on degree-14 quotient.")
 count=0
 for w in nodes:
  for z2 in [1]+nodes:
   if w==z2:continue
   r=z2*iv(w)%p
   PP=sum((int(s.numer(c))*iv(s.denom(c))%p*pow(r,j,p)*t**i for (i,j),c in P.terms()),zero)
   def ev(d):return sum((int(c.numerator)*iv(c.denominator)*pow(r,j,p)*t**i for (i,j),c in d.items()),zero)
   MM=sum((ev(q)*pow(w,i,p) for i,q in enumerate(mp,1)),zero)
   assert (PP.degree(),MM.degree())==(41,168) and PP.gcd(MM)==one
   count+=1
 assert count==25
 print(f"{p}: all 25 interior/positive pairs have full raw degrees (41,168) and coprime fifth-only/marker polynomials.")
print("Both tenth-type branches eliminated: no nonzero rank-one fourth v label in the D2=0 chart.")
