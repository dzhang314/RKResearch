from itertools import combinations
import sympy as S

T = S.Symbol("T")
a = S.symbols("a0:6")
d = S.symbols("d0:9")
q = S.symbols("q0:3")
B = S.prod(T-x for x in a)
P = sum(x*T**i for i, x in enumerate(d))
P_raised = T*P + B*(-d[8]*T**3 + sum(x*T**i for i, x in enumerate(q)))
assert S.Poly(P_raised, T).degree() == 8
assert all((P_raised-T*P).subs(T, x) == 0 for x in a)
print("The entire allowed clock commutator vanishes at all six original measured sites.")

sites = a[:4]
projectors = [S.prod((T-y)/(x-y) for j, y in enumerate(sites) if i != j)
              for i, x in enumerate(sites)]
for i, P_i in enumerate(projectors):
    for j, x in enumerate(sites):
        assert S.cancel(P_i.subs(T, x)) == int(i == j)
h = S.symbols("h0:4")
V = S.Matrix([[x**j for j in range(4)] for x in sites])
assert S.expand(V.det()-S.prod(y-x for x, y in combinations(sites, 2))) == 0
assert S.diag(*h).det() == S.prod(h)
assert (S.diag(*sites) * S.eye(4)[:, :3])[3, :] == S.zeros(1, 3)
print("Four distinct-clock projectors and the full-height Vandermonde pass; a three-axis plane stays local.")
