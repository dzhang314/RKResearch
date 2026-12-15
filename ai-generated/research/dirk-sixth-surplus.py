#!/usr/bin/env python3
"""Check the small determinant and resonance identities, not the rank proof."""
import sympy as s

x, t, mu, b, R, z, d = s.symbols("x t mu b R z d")
Q = s.Rational


def check(lhs, rhs):
    assert s.cancel(lhs - rhs) == 0, (s.factor(lhs), rhs)


def delta(w):
    return w[1]*w[3]*w[4] - 3*w[2]**2*w[4] + 2*w[2]*w[3]**2


u = [None, *s.symbols("w1:5")]
check(s.det(s.Matrix([[u[j], u[j+1], u[j+1]/(j+1)] for j in range(1, 4)])),
      -delta(u)/12)
a = [None] + [Q(1, j) - mu for j in range(1, 7)]
r = [None, 1]
for j in range(2, 6):
    r.append(r[-1]/a[j])
w = [None] + [r[j+1] - t*r[j] for j in range(1, 5)]
check(delta(w), 288*(1+mu*t)**2 / (
    (2*mu-1)**3*(3*mu-1)**3*(4*mu-1)**2*(5*mu-1)))
check(delta([None, -t*R, b, -t*b, 0]), 2*b**3*t**2)
check(delta([None, -t*R, 0, b, -t*b]), R*b**2*t**2)

for m in (1, 2):
    aa = [None] + [v.subs(mu, Q(1, m+1)) for v in a[1:]]
    r = [None] + [0]*m + [1]
    for j in range(m+2, 6):
        r.append(r[-1]/aa[j])
    w = [None] + [r[j+1] - t*r[j] for j in range(1, 5)]
    check(delta(w), (-48 if m == 1 else 2)*(t+m+1)**2)
    c = -m-1
    w = [None] + [v.subs(t, c) for v in w[1:]]
    assert r[1:] == ([0, 1, -6, 24, -80] if m == 1 else [0, 0, 1, -12, 90])
    assert w[1:] == ([1, -4, 12, -32] if m == 1 else [0, 1, -9, 54])
    P = [None]*m + [R]
    for j in range(m, 5):
        P.append(s.expand(x*P[-1] + b*w[j]))
    equations = [z*r[j]+d*P[j]-aa[j+1]*P[j+1] for j in range(m+1, 5)]
    equations += [z*r[5]+d*P[5]-aa[6]*x*P[5]-(1-aa[6]*c)*r[5]*b]
    case_a = [eq.subs({R: 0, b: 1}) for eq in equations]
    check(s.det(s.Matrix([[eq.coeff(v) for v in (z, d)] for eq in case_a[:2]])), x-c)
    solution = s.solve(case_a[:2], (z, d), dict=True)[0]
    check(case_a[2].subs(solution), (x-c)**3/(20 if m == 1 else 30))
    case_b = [eq.subs(d, 0) for eq in equations]
    solution = s.solve(case_b[0], z, dict=True)[0]
    remaining = [s.expand(eq.subs(solution)) for eq in case_b[1:3]]
    if m == 1:
        check(remaining[0].subs(x, 0), -b)
    check(s.det(s.Matrix([[eq.coeff(v) for v in (R, b)] for eq in remaining])),
          (Q(6, 5) if m == 1 else 3)*x**2*(x-c))
    check(remaining[0].subs(x, c), (2 if m == 1 else Q(27, 5))*R)

print("PASS: lift determinant, first rows, and both resonant eliminations")
