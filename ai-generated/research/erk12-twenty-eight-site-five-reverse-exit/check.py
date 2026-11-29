"""Small exact finite gates used by the arbitrary-mesh proof; no numerical search."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'erk12-twenty-two-real-lobatto'))
from build22 import K,Z,O,ev,dt,fac,trees,size,phi,fchart,pad,minus,span,merge
A,D,_=fchart()
assert len(merge(A,[Z]*len(A))[0])==9
c=[sum(r,Z)for r in A]
assert c==list(map(K,['0','1/3','2/3','1/3','1','1/2','1','1','1/2']))
# All three possible nonmidpoint interior aliases to an earlier forward clock are actually rough.
assert dt(A[1],c)!=c[1]**2/2
assert all(dt(A[i],[t*t for t in c])!=c[i]**3/3 for i in (2,3))
F0=phi(A)
rho=lambda t:pad(minus([Z]*(size(t)-1)+[K(size(t),fac(t))],[dt(q,F0(t))for q in D]),7)
assert all(not any(rho(t))for n in range(1,6)for t in trees(n))
u6=[rho(t)for t in trees(6)]
u7=[rho(t)for t in trees(7)if len(t)!=1]
assert len(span(u6))==2 and len(span(u6+u7))==4
assert all(not ev(r,v)for r in u6+u7 for v in (Z,K(1,2),O))
assert all(not ev(rho(t),v)for t in trees(7)for v in (Z,O))
# Rank-two six-mode basis and exact physical midpoint unary compensation.
h0=[Z,O,-3*O,2*O]
h1=[Z,O,-7*O,18*O,-20*O,8*O]
assert len(span([pad(h0,7),pad(h1,7)]+u6))==2
for t in trees(6):
    p=rho(t)
    assert ev(rho((t,)),K(1,2))==sum((a*K(1,2)**(j+1)/(j+1)for j,a in enumerate(p)),Z)
# Centered monic seven-site Lobatto polynomial, with both ordinary endpoints and midpoint.
L7=[F(0),-F(5,33),F(0),F(35,33),F(0),-F(21,11),F(0),F(1)]
mu=lambda n:F(1,n+1)if n%2==0 else F(0)
assert all(sum((a*mu(j+k)for k,a in enumerate(L7)),F(0))==0 for j in range(5))
# The Gram witness density is ((1-z)/2)(1-z²), with positive open-interval sign.
# Primitive factors in z (ascending); derivative w.r.t. x is twice derivative in z.
H0=[F(1,32),F(0),-F(1,16),F(0),F(1,32)]
H1=[F(1,96),F(0),F(0),F(0),-F(1,32),F(0),F(1,48)]
assert [2*i*a for i,a in enumerate(H0)if i]==[0,-F(1,4),0,F(1,4)]
assert [2*i*a for i,a in enumerate(H1)if i]==[0,0,0,-F(1,4),0,F(1,4)]
print('nine actual forward rows and all derivative-space, midpoint, alias, primitive and Lobatto gates passed.')
