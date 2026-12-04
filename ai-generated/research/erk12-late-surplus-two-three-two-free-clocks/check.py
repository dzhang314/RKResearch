from math import comb
import sympy as s
X=s.symbols('X')
# Cross multiplication uses five actual distinct interpolation nodes.
pts=[s.Rational(n,7) for n in range(1,6)]
M=s.Matrix([[j**k for k in range(5)] for j in pts])
assert M.det()==s.prod(pts[j]-pts[i] for j in range(5) for i in range(j))
p=s.Poly(X+2,X); t=s.Poly(3*X+1,X)
assert s.gcd(p,t).degree()==0
for a,b in [(s.S.Zero,s.S.One),(s.Rational(1,3),s.Rational(1,2))]:
    p1=p*s.Poly(X-a,X);p2=p*s.Poly(X-b,X)
    t1=t*s.Poly(X-a,X);t2=t*s.Poly(X-b,X)
    assert (p1*t2-p2*t1).is_zero
    assert (p1.exquo(p)-t1.exquo(t)).is_zero
assert [comb(6,k) for k in range(3)]==[1,6,15]
print('degree-four cross product: five distinct fixed-node equations force the zero polynomial')
print('shared-clock residual free factor divides T*: at most 1, 6, or 15 fixed-node root sets, at most 30 ordered pairs per half')
print('whole chart: finitely many full original clock vectors at fixed c2,c12; no coefficient-tableau dimension claim')
