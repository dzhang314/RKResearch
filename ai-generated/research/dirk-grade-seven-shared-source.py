"""Exact scalar checks for the cumulative DIRK rank gain, not a tableau proof."""
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

c, chi = s.symbols("c chi")
D = s.diag(1, 1, 1, c)
for j in range(1, 4):
    D[j, j - 1] = 1
q = [s.eye(4)[:, 0]]
for j in range(6):
    q.append(D*q[-1])

def h(k):
    return s.Rational(2*(k + 1), k + 3)

P = s.Matrix([[*list(q[k - 1]), h(k), h(k)*q[k][3]] for k in range(1, 7)])
assert s.factor(P.det()) == -c**2*(c - 1)**2/s.Integer(630)
A = P[:, :5].subs(c, 0)
A[:, 4] = A[:, 4] - chi*A[:, 0]
assert A[:5, :].det() == s.Rational(1, 70)
assert list(s.linsolve((A, P[:, 5].subs(c, 0)))) == [(10*chi - 10, -2, 2, 0, 10)]

M = s.Matrix([
    [1, 0, 0, 0],
    [1, 1, 0, -s.Rational(15, 2)],
    [1, 2, 1, -6*c - 12],
    [1, 3, c + 2, -s.Rational(21, 4)*c*c - s.Rational(21, 2)*c - s.Rational(63, 4)],
])
assert s.factor(M.det()) == s.Rational(3, 4)*(c - 1)**2
assert list(s.linsolve((M[:, :3].subs(c, 1), M[:, 3].subs(c, 1)))) == [(0, -s.Rational(15, 2), -3)]

r = s.symbols("r")

def moment(j, z):
    z = s.sympify(z)
    return z**(j + 4)/(j + 4) - (1 + r)*z**(j + 3)/(j + 3) + r*z**(j + 2)/(j + 2)

assert s.factor(moment(0, r)*moment(1, 1) - moment(0, 1)*moment(1, r)) == r**3*(r - 1)**3/120

def floor(p, threshold):
    q = p//2
    ds = [3, threshold] + [k*(2*k + 1) for k in range(3, q + 1)]
    return (p+1)//2 + 1 + sum(p+1 - 2*d for d in ds if d <= q)

assert [floor(p, 7) for p in range(14, 21)] == [18, 21, 23, 26, 28, 31, 33]
assert floor(256, 7) == 1318
assert all(floor(p, 7)-floor(p, 8) == min(2, max(0, p-13)) for p in range(12, 257))
print("PASS: shared-source determinants, row solutions, and cumulative stage counts")
