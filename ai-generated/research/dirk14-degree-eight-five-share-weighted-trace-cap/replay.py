from itertools import combinations
import sympy as S

for n in range(7):
    for endpoints in range(3):
        k = n+endpoints
        if k >= 8:
            continue
        if k == 7:
            assert endpoints > 0
        assert (2*k if k <= 6 else 2*(k-1)+1) <= 13
print("Eight pooled sites are required by the scalar square and endpoint-modified square budgets.")

nodes = (0, 1, -3, -2, S.Rational(2, 9), S.Rational(7, 9), 4, 5)
for end in (0, 1):
    T = S.Symbol("T")
    hull = S.prod(T-node for i, node in enumerate(nodes[:-1]) if i != end)
    test = hull**2*(T if end == 0 else 1-T)
    assert S.Poly(test, T).degree() == 13
    assert all(test.subs(T, x) == 0 for x in nodes[:-1])
    assert S.integrate(test, (T, 0, 1)) > 0
proper = nodes[2:]
A = S.Matrix([[x**j for x in proper] for j in range(1, 7)])
assert A.det() == S.prod(proper)*S.prod(y-x for x, y in combinations(proper, 2)) != 0
print("The six true padded moments resolve the six proper pooled values, without a weight sign assumption.")

X = S.diag(*proper[:5])
axes = S.eye(5)[:, :3]
assert axes.row_join(X*axes).rank() == 3
V = S.Matrix([[1,x,x**2] for x in proper[:5]])
assert V.row_join(X*V).rank() == 4
print("Localized three axes and a full-support rank-three flag have the asserted distinct next ranks.")
