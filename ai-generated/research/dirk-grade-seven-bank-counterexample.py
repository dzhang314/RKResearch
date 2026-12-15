"""A rational counterexample to the truncated matrix argument, not a DIRK tableau."""
from sympy import Matrix, Rational as Q, diag, eye

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

n = 6
M = diag(-1, -2, 0, 0, -2, -1)
for j in range(1, n):
    M[j, j - 1] = 1
Y = Matrix([
    [17, 0, 0, 0, 0, 0],
    [2, -3, 0, 0, 0, 0],
    [-2, 5, 1, 0, 0, 0],
    [2, -7, 0, 1, 0, 0],
    [Q(126, 143), -Q(1541, 1001), -Q(36011, 9009), Q(72071, 9009), -15, 0],
    [-Q(35109, 10010), Q(828539, 36036), -Q(1769536, 45045),
     Q(139697, 1716), -Q(142135, 858), Q(1648, 429)],
])
S = eye(n)
for i in range(n):
    for j in range(i + 1, n):
        z = sum(Y[j, k] * S[k, i] for k in range(i, j))
        if Y[j, j] == Y[i, i]:
            assert z == 0
        else:
            S[j, i] = -z / (Y[j, j] - Y[i, i])
assert Y * S == S * diag(*Y.diagonal())

w = eye(n)[:, 0]

def v(t):
    return (eye(n) - t * M).inv() * w

rho, p = Q(1), [v(2)]
for t in range(2, 7):
    d = Q((t + 1) * (2 * t + 1) * (t + 3), t * (t + 2) * (2 * t + 3))
    z = Y * v(t + 1) - d * v(t)
    assert z == z[0] * w and d != 0
    rho /= d
    p.append(rho * v(t + 1))
assert Matrix.hstack(*p).det() == Q(16, 2309870209130859375)

K = Y.inv()
X, B, u = S.inv() * K * S, S.inv() * K * M * S, S.inv() * K * w
p = [S.inv() * z for z in p]
p.append(X * p[-1])
q0 = X.inv() * p[0]

def in_line(x, r):
    return Matrix.hstack(x, r).rank() <= 1

assert X == diag(*X.diagonal()) and X.det() != 0 and B.is_lower
assert X * q0 == p[0] and u != Matrix.zeros(n, 1)
assert Matrix.hstack(*p[:n]).rank() == n
for k in range(1, 7):
    assert in_line(X * p[k - 1] - p[k], u)
    assert in_line(B * p[k - 1] - p[k] / (k + 1), u)

XX = diag(0, X)
BB = Matrix.vstack(Matrix.zeros(1, 7), Matrix.hstack(p[0] - B * q0, B))
uu = Matrix.vstack(Matrix([0]), u)
pp = [Matrix.vstack(Matrix([1]), q0)] + [Matrix.vstack(Matrix([0]), z) for z in p]
assert BB.is_lower and Matrix.hstack(*pp[:7]).rank() == 7
for k in range(7):
    assert in_line(XX * pp[k] - pp[k + 1], uu)
    assert in_line(BB * pp[k] - pp[k + 1] / (k + 1), uu)
print("PASS: exact grade-seven projected bank and its zero-first-row lift")
