"""Isolate the two finite numerical premises of the eleven-site theorem.
Only the first nine rows of the pinned example are used; no later nodes,
weights, or taps of the example occur in the exclusion."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from fractions import Fraction as F
import hashlib,os
name='dirk14-eleven-active-rough-weight-physical-order-eleven'
d=Path(__file__).resolve().parent.parent/name
if not d.exists():d=Path(os.environ['RK_RESEARCH_DIR'])/name
raw=(d/'SHA256SUMS').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='80d581c8d97b1b9a206331f5514ca1d437134b5f5144fd6e65f2650dda5defed'
for line in raw.decode().splitlines():
 digest,k=line.split();assert hashlib.sha256((d/k).read_bytes()).hexdigest()==digest
sp=spec_from_file_location('core_geometry',d/'geometry.py');g=module_from_spec(sp);sp.loader.exec_module(g)
Z,O,X,A,P,M=g.Z,g.O,g.X,g.A,g.P,g.M
cc=g.c0;S=cc[5];aa=g.Ao
def ap(v):return [g.dot(a,v)for a in aa]
def ckzero(t,eps='1e-100'):assert 0 in t and abs(t).upper()<A(eps)
def interval(t,lo,hi):assert A(lo)<t<A(hi)
h=[i-c**3/3 for i,c in zip(ap([x*x for x in cc]),cc)];f=ap(h)
for x,y in zip(h,[g.g.scale**3*t for t in g.g.h[:9]]):ckzero(x-y)
for x,y in zip(f,g.f0):ckzero(x-y)
for i in (0,2,4,5,6,7,8):ckzero(h[i])
ckzero(h[1]+h[3]);interval(h[1],'.00277','.00278')
for i in [1,3,*g.ids]:g.nz(f[i])
for i in (0,5):ckzero(f[i])
for i in range(9):ckzero(sum(aa[i],Z)-cc[i])
# Interpolation on the original five genuine values, not an ancillary quartic.
p=P(g.sole(g.vand([cc[i]for i in g.ids],5),[f[i]for i in g.ids]))
for i in g.ids:ckzero(p(cc[i])-f[i])
interval(p[4],'2.68','2.69');g.nz(p(0));g.nz(p(S))
mu=[g.I(X*(X-S)*p*X**k)for k in range(8)]
H=M([mu[i:i+4]for i in range(4)])
interval(H.det(),'-5.4046e-21','-5.4045e-21')
Q=P(g.sole(H,[-v for v in mu[4:]])+[O]);q=Q.coeffs()[::-1];dq=Q.derivative().coeffs()[::-1]
for j in range(4):ckzero(g.I(X*(X-S)*p*Q*X**j))
syl=M([[Z]*i+q+[Z]*(2-i)for i in range(3)]+[[Z]*i+dq+[Z]*(3-i)for i in range(4)])
interval(syl.det(),'-.00031265','-.00031263')
for x,l,u in zip(Q.coeffs(),('.1182','-.9611','2.4250','-2.5751','.9999'),('.1183','-.9610','2.4251','-2.5750','1.0001')):
 interval(x,l,u)
# Rational Lobatto rule on 0,u,1-u,1: the power sums satisfy
# S_j = S_{j-1}-S_{j-2}/5. This gives the sixth moment independently.
ss=[F(2),F(1)]
for j in range(2,7):ss.append(ss[-1]-ss[-2]/5)
delta=(5*ss[6]+1)/12-F(1,7);assert delta==F(1,2100)
bad=ap([x**6 for x in cc])[5]-S**7/7
ckzero(bad-S**7/2100);interval(bad,'.00027313','.00027315')
print('Original active indices 3,5,7,8,9 have h=0 and f nonzero; at the repeated index pair 2,4 the opposite h entries and both f entries are nonzero.')
print('The five-data quartic has leading coefficient in (2.68,2.69) and is nonzero at both measured anchors 0,s.')
print('Hankel determinant in (-5.4046e-21,-5.4045e-21); the unique monic quartic has discriminant in (-0.00031265,-0.00031263), so it cannot be the product of four real linear factors.')
print('The actual sixth-stage size-eight primitive discrepancy is s^7/2100, in (0.00027313,0.00027315). No choice of the remaining eleven rows or any real signed weights completes this eleven-distinct-physical-support case to order fourteen.')
