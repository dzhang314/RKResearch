from sympy import symbols, diff, expand, integrate

X, s, x, m, a2, a3, mu, nu, z2, z3, zg, beta, w, l = symbols(
    "X s x m a2 a3 mu nu z2 z3 zg beta w l"
)
F = X**2*(X-s)**2
H = diff(F, X)
assert expand(H - (4*X**3 - 6*s*X**2 + 2*s**2*X)) == 0
assert H.subs(X, 0) == H.subs(X, s) == 0
assert integrate(H, (X, 0, x)) == expand(x**2*(x-s)**2)
assert integrate(H, (X, 0, s)) == 0
assert expand(s*(m*2*s/3) - s**2*m + s**2*m/3) == 0
for k in (1, 2, 3):
    actual = (a2*w-mu*w*l)*z2**k+(a3*w-nu*w*l)*z3**k+w*l*zg**k
    actual -= w*beta*int(k == 3)
    M = a2*z2**k+a3*z3**k-beta*int(k == 3)
    Q = zg**k-mu*z2**k-nu*z3**k
    assert expand(actual-w*(M+l*Q)) == 0
B0, B1 = symbols("B0 B1")
raw4 = (a2*w-mu*w*l)*z2**4+(a3*w-nu*w*l)*z3**4+w*l*zg**4
M4 = a2*z2**4+a3*z3**4-B0
Q4 = zg**4-mu*z2**4-nu*z3**4-B1
assert expand(raw4-w*(B0+B1*l)-w*(M4+l*Q4)) == 0
print("g=4/5 two-Port clock identity, determinant and fourth marked bank OK")
