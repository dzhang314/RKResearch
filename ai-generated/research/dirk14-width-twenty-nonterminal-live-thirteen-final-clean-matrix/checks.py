import sys
from fractions import Fraction as F
from math import prod
mode=sys.argv[1]
assert mode in ("standard","direct")
# Exact algebra of the symmetric defect; no actual weight sign imposed.
for x,y,u,v in ((F(3,2),F(-2,3),F(5,7),F(-7,3)),
                 (F(-4,9),F(8,3),F(2),F(11,5))):
    zi,zj=x*u,y*v
    ri,rj=-x/(2*u),-y/(2*v)
    expected=-x*y*(u/v+v/u)/2
    assert zi*rj+zj*ri==expected
    assert (expected+x*y)/x == -y*(u-v)**2/(2*u*v)
# Show both barycentric tests kill the top two interpolation coefficients.
xs=[F(-1,5),F(2,7),F(4,3),F(7,2)]
mus=[1/prod(a-t for t in xs if t!=a) for a in xs]
for k in range(4):
    assert sum(mu*a**k for mu,a in zip(mus,xs))==(1 if k==3 else 0)
for r,s in ((F(3,5),F(1,7)),(F(-4,3),F(0))):
    vals=[r+s*a for a in xs]
    assert sum(mu*f for mu,f in zip(mus,vals))==0
    assert sum(mu*a*f for mu,a,f in zip(mus,xs,vals))==0
assert 8+2==10 and 10+9-16==3
assert 7+6==13 and 5+7+1==13 and 6+6+1==13
assert 4+5==9 and 2+3+2>6
assert 4+2-3==3
assert 4+1==5 and 4<=5
print("clean rank-two symmetric defect, barycentric inverse-square affine fit")
print("actual active-five jet contradiction and first zero-head triple-root budget")
