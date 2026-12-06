"""Independent exact algebra and binary operation tests."""
from output import *
import random
rng=random.Random(20261206)
# Equality of the exact expressions for every consistent rational b and
# all slopes, and explicit identity for inconsistent rounded b.
for s in range(2,25):
 for j in range(30):
    b=[Q(rng.randrange(-100,101),rng.randrange(1,63))for _ in range(s-1)]
    b.append(1-sum(b));K=[tuple(Q(rng.randrange(-100,101),rng.randrange(1,63))for _ in range(3))for _ in b]
    h=Q(rng.randrange(1,32),rng.randrange(1,29))
    E=tuple(h*(K[0][r]+sum(b[i]*(K[i][r]-K[0][r])for i in range(1,s)))for r in range(3))
    assert exact_increment(K,b,h)==E
    c=[rn(v,11)for v in b];e=sum(c)-1
    d=exact_increment(K,c,h);f=exact_increment(K,effective(c),h)
    assert tuple(a-h*e*k for a,k in zip(d,K[0]))==f
print('690 exact rational equivalence and effective-weight identities.')
# No under/overflow: exact constant output formation for all binary
# coefficients, any representable finite K and H, even if sum(b)!=1.
for q in (5,11,24,53,113):
 with g.context(precision=q):
    for j in range(100):
        b=[rn(Q(rng.randrange(-100,101),rng.randrange(1,63)),q)for _ in range(rng.randrange(2,33))]
        k=tuple(g.mpfr(Q(rng.randrange(-100,101),rng.randrange(1,63)))for _ in range(3))
        h=g.mpfr(Q(rng.randrange(1,32),rng.randrange(1,29)))
        d,_=centered([k]*len(b),b,h,q)
        assert d==tuple(h*a for a in k)
print('500 constant-slope cases, arbitrary finite rounded weights and non-dyadic intended steps.')
# Counterexample: explicit midpoint q-bit stages of a genuine affine
# equation f(y)=1-2y+2eps*y (this operation order), h=1, y0=0.
# K1=1, K2=eps and center loses eps completely.
for q in (4,11,24,53,113):
 with g.context(precision=q):
    F=g.mpfr;e=F(Q(2)**(-q-2));f=lambda y:(F(1)-F(2)*y)+(2*e)*y
    y=F(0);k1=f(y);k2=f(y+F('0.5')*k1);assert k1==1 and k2==e
    K=[(k1,),(k2,)];b=(Q(0),Q(1))
    direct0=direct(K,b,F(1),q);anchored,_=centered(K,b,F(1),q)
    assert direct0==(e,)and anchored==(F(0),)
print('Exact midpoint counterexample: centered output can lose a small complete increment.')
# Random mixed-scale slopes, including near-anchor and opposing signs.
for q in (5,11,24,53):
 with g.context(precision=q):
  F=g.mpfr
  for n in range(2,17):
   for k in range(12):
    b=[rn(Q(rng.randrange(-20,21),rng.randrange(1,13)),q)for _ in range(n-1)]
    b.append(rn(1-sum(b),q));K=[tuple(F(Q(rng.randrange(-99,100),rng.randrange(1,13)))for j in range(4))]
    for i in range(1,n):
      if k%2:K.append(tuple(F(Q(v)*(1+Q(rng.randrange(-5,6),128)))for v in K[0]))
      else:K.append(tuple(F(Q(rng.randrange(-99,100),rng.randrange(1,13)))for j in range(4)))
    h=F(Q(2)**rng.randrange(-8,9));d=direct(K,b,h,q);a,p=centered(K,b,h,q)
    fixed_slopes(None,K,b,h,q,d);fixed_slopes(None,K,b,h,q,a,p)
print('720 exact mixed-scale binary path error-bound checks.')
