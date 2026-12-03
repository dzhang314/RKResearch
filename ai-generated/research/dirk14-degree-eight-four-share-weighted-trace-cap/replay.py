from itertools import combinations
import sympy as S

y, z, T = S.symbols("y z T")
p = T*(T-y)*(T-z)
Jp = S.integrate(p, T)
JTp = S.integrate(T*p, T)
assert Jp.subs(T, 0) == JTp.subs(T, 0) == 0
K = Jp.subs(T, z)*JTp.subs(T, y)-JTp.subs(T, z)*Jp.subs(T, y)
assert S.factor(K) == -y**3*z**3*(y-z)**3/120
print("The two original quiet scalar reads have their exact nonzero primitive determinant.")

xs, ws, taps = (S.symbols(q+"0:7") for q in ("x", "w", "t"))
for i in range(7):
    j1 = sum(taps[k]*ws[k]*xs[k] for k in range(i+1))-ws[i]*xs[i]**2/2
    j2 = sum(taps[k]*ws[k]*xs[k]**2 for k in range(i+1))-ws[i]*xs[i]**3/3
    raw = sum(taps[k]*ws[k]*xs[k]*(xs[k]-xs[i]) for k in range(i))+ws[i]*xs[i]**3/6
    assert S.expand(j2-xs[i]*j1-raw) == 0
print("The lower triangular first-live formula has the +wX^3/6 sign at all seven physical rows.")

for n in range(6):
    for endpoint_count in range(3):
        support_count = n+endpoint_count
        power = 2*support_count if support_count <= 6 else 2*(support_count-1)+1
        assert power <= 13
        if support_count == 7:
            assert endpoint_count == 2
labels = (-5, -2, S.Rational(1, 7), S.Rational(2, 7), S.Rational(5, 7), 2, 4)
masses = (3, -1, -2, 5, -3, 2, -7)
for K in combinations(range(7), 6):
    A = S.Matrix([[masses[k]*labels[k]**j for k in K] for j in range(1, 7)])
    factor = S.prod(masses[k]*labels[k] for k in K)
    factor *= S.prod(labels[j]-labels[i] for i, j in combinations(K, 2))
    assert A.det() == factor != 0
print("Scalar hull-square degrees and all seven six-slot signed Vandermonde guards pass.")
