"""Exact scalar-affine ERK witness and one-pole blind-direction replay."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from sympy import Matrix, Rational as Q, expand, ones, symbols

# The canonical replay's main guard leaves only its helper definitions here.
helpers = run_path(str(Path(__file__).with_name("canonical-rk-realization") / "minimal_check.py"))
tree_data, rooted_output = helpers["tree_data"], helpers["output"]

def scalar_jets(A, b, a, g, y0):
    c = A * ones(A.rows, 1)
    exact, stage, out = [y0], [], []
    for n in range(len(a)):
        exact.append(expand((g[n] + sum(a[j] * exact[n-j] for j in range(n+1))) / (n+1)))
        k = Matrix([expand(ci**n * (a[n]*y0+g[n]) + sum(
            a[j]*ci**j*stage[n-1-j][i] for j in range(n))) for i, ci in enumerate(c)])
        out.append((b*k)[0])
        stage.append(A*k)
    return [expand(x-y) for x, y in zip(out, exact[1:])], out, exact[1:]

def fraction(x):
    return Fraction(*map(int, x.as_numer_denom()))

A = Matrix([[0, 0, 0, 0, 0], [1, 0, 0, 0, 0],
            [Q(1, 4), Q(1, 4), 0, 0, 0],
            [Q(23, 125), Q(-22, 125), Q(24, 125), 0, 0],
            [0, Q(6, 25), Q(4, 25), Q(1, 5), 0]])
b = Matrix([[Q(1, 36), Q(11, 96), Q(-4, 9), Q(125, 288), Q(125, 144)]])
a, g = symbols("a0:5"), symbols("g0:5")
y0 = symbols("y0")
residual, out, exact = scalar_jets(A, b, a, g, y0)
e5 = ((a[0]**2+a[1])*g[2] - (a[0]*a[1]+a[2])*g[1] + (a[1]**2-a[0]*a[2])*g[0])/60
assert residual[:4] == [0]*4 and expand(residual[4]-e5) == 0
assert all(x.subs(dict.fromkeys(g, 0)) == 0 for x in residual)
forcing = {**dict.fromkeys(a+g, 0), a[1]: 1, g[2]: 1, y0: 0}
assert out[4].subs(forcing) == Q(1, 12) and exact[4].subs(forcing) == Q(1, 15)
assert (b*A**5*ones(5, 1))[0] == 0

ts, _, densities = tree_data(4)
rows = [{j: fraction(A[i,j]) for j in range(i) if A[i,j]} for i in range(5)]
assert all(w*d == 1 for w,d in zip(rooted_output(rows, list(map(fraction,b)), ts), densities))

# Same canonical tree list, now one stage per tree with branch multiplicities.
assert ts == [(), (0,), (0,0), (1,), (0,0,0), (0,1), (2,), (3,)]
rows = list(map(Counter, ts))
b8 = [Fraction(k,24) for k in (9,1,20,6,1,-25,11,1)]
assert [24*w for w in rooted_output(rows, b8, ts)] == [24,12,8,4,6,-21,26,1]
A8 = Matrix([[rows[i][j] for j in range(8)] for i in range(8)])
X = symbols("X0:4")
err, _, _ = scalar_jets(A8, Matrix([b8]), X, [0]*4, Q(1))
assert err == [0, 0, 0, X[0]*X[2]-X[1]**2]
t, u, p, q = symbols("tau0 tau1 theta0 theta1")
assert not expand(err[3].subs({X[j]: t*p**j for j in range(4)}))
assert not expand(err[3].subs({X[j]: t*p**j+u*q**j for j in range(4)}) - t*u*(p-q)**2)
assert err[3].subs({X[0]: 0, X[1]: 1, X[2]: 0}) == -1
assert scalar_jets(A8, Matrix([b8]), (1,0,0,0,0), [0]*5, Q(1))[0][-1] == -Q(1,120)

print("Verified: homogeneous order 5; ordinary and scalar affine order 4.")
