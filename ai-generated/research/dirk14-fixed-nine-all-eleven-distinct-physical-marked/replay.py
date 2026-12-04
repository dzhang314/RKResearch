"""Outward arithmetic for every four-anchor pencil and the fixed sextic.
No choices of the new rows, stages, or weights enter this certificate."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from itertools import permutations,combinations
import os,hashlib
here=Path(__file__).resolve().parent
def pin(name,h):
 d=here.parent/name
 if not d.exists():d=Path(os.environ['RK_RESEARCH_DIR'])/name
 raw=(d/'SHA256SUMS').read_bytes()
 assert hashlib.sha256(raw).hexdigest()==h
 for line in raw.decode().splitlines():
  a,b=line.split();assert hashlib.sha256((d/b).read_bytes()).hexdigest()==a
 return d
pin('dirk14-fixed-inlet-eleven-distinct-marked-sites','ea216c4409eb5456cb649155a51d76b87baad54429952739e12aaa7b44abc629')
base=pin('dirk14-eleven-active-rough-weight-physical-order-eleven','80d581c8d97b1b9a206331f5514ca1d437134b5f5144fd6e65f2650dda5defed')
sp=spec_from_file_location('original_nine',base/'geometry.py');g=module_from_spec(sp);sp.loader.exec_module(g)
X,O,Z,A,P,M,I=g.X,g.O,g.Z,g.A,g.P,g.M,g.I
s=g.s
def detpoly(m):
 out=P([]);n=len(m)
 for v in permutations(range(n)):
  a=P([1])
  for j,k in enumerate(v):a*=m[j][k]
  out+=(-a if sum(v[i]>v[j]for i in range(n)for j in range(i+1,n))%2 else a)
 return out
def resultant(U,V):
 m,n=U.degree(),V.degree();u,v=U.coeffs()[::-1],V.coeffs()[::-1]
 return M([[Z]*i+u+[Z]*(n-i-1)for i in range(n)]+[[Z]*i+v+[Z]*(m-i-1)for i in range(m)]).det()
def interval(x,a,b):assert A(a)<x<A(b)
# Five arbitrary four-of-five choices; here t is the variable of the determinant polynomials.
base_mu=[I(X*(X-s)*g.pr*X**i)for i in range(8)]
rlow=['1.16e-172','2.98e-186','4.79e-184','1.04e-162','1.47e-168']
plow=['1.13e-28','1.45e-30','2.64e-31','7.60e-25','1.74e-26']
for n,k in enumerate(g.ids):
 T=g.hull(g.xr[:n]+g.xr[n+1:])
 mu=[P([v,I(X*(X-s)*T*X**i)])for i,v in enumerate(base_mu)]
 minors=[detpoly([mu[i+t:i+t+4]for i in range(4)])for t in range(2)]
 assert [v.degree()for v in minors]==[4,4]
 assert abs(resultant(*minors))>A(rlow[n])
 z=-g.pr(0)/g.nz(T(0));p0=g.pr+z*T;mm=[I((X-s)*p0*X**i)for i in range(9)]
 assert abs(M([mm[i:i+5]for i in range(5)]).det())>A(plow[n])
 if k==4:  # old stage 5 has been omitted, hence s is no longer an interpolation anchor
  z=-g.pr(s)/g.nz(T(s));ps=g.pr+z*T;mm=[I(X*ps*X**i)for i in range(9)]
  interval(M([mm[i:i+5]for i in range(5)]).det(),'-2.123e-25','-2.122e-25')
 else:assert 0 in T(s) and abs(g.pr(s))>A('.004')
# One signed orthogonal sextic handles all two- and three-old-anchor short rules.
v=[I(X*(X-s)*X**i)for i in range(12)];H=M([v[i:i+6]for i in range(6)])
interval(H.det(),'-1.4520e-24','-1.4518e-24')
J=P(g.sole(H,[-a for a in v[6:]])+[O])
for j in range(6):assert 0 in I(X*(X-s)*J*X**j)
rr=[g.near(J,t,.00001,140)for t in (.063258,.201377,.389987,.596471,.785166,.990418)]
for i,z in enumerate(rr):
 for y in rr[:i]:g.nz(z-y)
for aux,k,lo,count in ((P([1]),4,'6.50e-8',150),(X,3,'5.03e-9',200),(X-s,3,'1.13e-7',200)):
 minors=[]
 for subset in combinations(rr,k):
  Q=aux*g.hull(subset)
  for i,j in combinations(g.ids,2):
   minors.append(abs(g.f0[i]*Q(g.c0[j])-g.f0[j]*Q(g.c0[i])))
 assert len(minors)==count and all(t>A(lo)for t in minors)
print('Every one of the five four-anchor quartic pencils has coprime shifted Hankel determinants; all five zero-origin specializations and the extra zero-s specialization have nonsingular five-node moment obstructions.')
print('The fixed signed 6-by-6 Hankel determinant is in (-1.4520e-24,-1.4518e-24); all six roots of its monic orthogonal sextic are real and separated.')
print('All 150 quartic-divisor, 200 origin-cubic-divisor and 200 s-cubic-divisor pair minors are separated from zero, by 6.50e-8, 5.03e-9, and 1.13e-7 respectively.')
print('The two simultaneous marked supports and the one- or two-collision rank argument then exclude every completion with exactly eleven physical nonzero b_i f_i entries at eleven distinct clocks, without prescribing any old active subset.')
