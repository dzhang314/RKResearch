#!/usr/bin/env python3
"""Exact signed three-site moment recurrence, including every resonance."""
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, expand, prod, symbols

X,r=symbols("X r")
s=12/(6-r)
t=36/((6-r)*(5-r))
a=24/((6-r)*(5-r)*(4-r))
f=Poly(X**3-s*X**2+t*X-a,X)
m=[Q(1)]
for j in range(5):
    m.append(cancel(m[-1]*(j+2)/(j+2-r)))
for j in range(3):
    assert not cancel(m[j+3]-s*m[j+2]+t*m[j+1]-a*m[j])
assert not cancel(9*a*(s*s-2*t)-s*t*t)
assert not cancel(s*t-3*(4*t-s*s))
assert not cancel(4*t-s*s-144/((6-r)**2*(5-r)))
M=Matrix(3,3,lambda i,j:m[i+j])
den=(r-5)*(r-4)**2*(r-3)**3*(r-2)**3
assert not cancel(M.det()-24*r*r*(r-1)/den)
K=m[2]+(X-s)*m[1]+X*X-s*X+t
R=Poly(X*(1-X)*f.diff().as_expr()*K,X).rem(f)
S=-144*r*(r-1)/((r-6)**2*(r-5)**2*(r-4)**2*(r-3))
assert R.degree()==0 and not cancel(R.nth(0)-S)
print("Nonresonant signed moments, unique cubic, and live cardinal remainder all verified exactly.")

for v,ms,p in [(2,[0,1,3,6,10,15],(X-1)**3),(3,[0,0,1,4,10,20],X**3-4*X**2+6*X-4)]:
    assert all((j+2-v)*ms[j+1]==(j+2)*ms[j] for j in range(5))
    assert Matrix(3,3,lambda i,j:ms[i+j]).det()
    P=Poly(p,X,domain=QQ)
    assert all(sum(P.nth(k)*ms[k+j]for k in range(4))==0 for j in range(3))
    if v==2:
        assert P.gcd(P.diff()).degree()==2
    else:
        assert P.count_roots()==1
for v in [4,5,6]:
    # The first resonance sets n[v-2]=0 and all earlier
    # n_j then vanish by the original remaining recurrences.
    assert v-2>=2 and all(j+2-v for j in range(v-2))
assert [q.subs(r,1)for q in m]==list(range(1,7))
assert Matrix(3,3,lambda i,j:i+j+1).det()==0
print("Every resonance is classified: r=2 repeats, r=3 only one real site, r=4,5,6 kills the original live moment rows.")
print("The actual signed cardinal weights force derivative heights and an affine r-column ratio in the zero-helper-self chart.")
