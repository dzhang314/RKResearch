"""Exact movable reverse-clock gates for sdirk16-ap-spacing.md (SymPy)."""
import sympy as s

if not __debug__:
    raise RuntimeError("Run without optimization so every exact check executes.")


def eq(p, q=0):
    assert s.cancel(p - q) == 0


def mod_coprime(p, q, x):
    def reduce(f):
        f = s.Poly(f, x, domain=s.QQ).clear_denoms()[1]
        g = s.Poly(f, x, modulus=101)
        assert f.degree() == g.degree()
        return g

    assert reduce(p).gcd(reduce(q)).degree() == 0


a, b, t, X, z, beta = s.symbols("a b t X z beta")
L = s.Matrix([[1, 0, 0], [a-1, 1, 0], [b-1-t, t, 1]])
x = s.Matrix([1, a, b])
C = s.diag(*x)
g = L*x - C*x/2
d = L*C*x - C**2*x/3
Lg = L*g
g2, g3 = g[1], g[2]


def J(K, y):
    return s.integrate(K, (X, 0, y))


def mu(K, y):
    return J(K, y) - K.subs(X, y)


K = [(X-1)*X**j for j in range(3)]
rows = [[mu(k, y) for k in K] for y in (1, a)]
m = s.Matrix(rows)
assert s.gcd(m[:, 0:2].det(), m[:, [0, 2]].det()) == a - 1
eq(Lg[1] - g2, (a-1)/2)
eq(d[1] - 2*(Lg[1] + a*g2)/3)
eq(3*d[2] - 2*(Lg[2] + b*g3), 2*t*(a-1)*(2*a-b-1))
f = a*a-4*a+2
eq(2*g2, -f)
eq(g3.subs(t, 0), -(b*b-4*b+2)/2)
eq(mu((X-a)*(X-b), 1), (a+b)/2-s.Rational(2, 3))
assert all(s.gcd(f, a+B-s.Rational(4, 3)) == 1 for B in (4-a, 2*a-1))
print("rank-three and zero-second-defect regular gates: no admissible common roots")

D = a**3-7*a**2+10*a-2
R = 2*g2*(Lg[2]-g3)-(b-1)*g3
eq(R.subs(t, 0), -(a-b)*(b-1)*(a+b-4)/2)
eq(R.subs(b, 2*a-1), (a-1)*(D*t+2*(a-1)*(3*a-5))/2)
eq(D.subs(a, s.Rational(5, 3)), -s.Rational(4, 27))
Q = X**2 - 4*X/3 + beta
eq(mu(Q, 1))
eq(Q.subs(X, a)-2*g2*Q.subs(X, 1),
   (a-1)*((a-3)*beta+2*(a+1)/3))
Q = Q.subs(beta, -2*(a+1)/(3*(a-3)))
match = Q.subs(X, b)-2*g3*Q.subs(X, 1)
eq(match.subs({b:4-a, t:0}, simultaneous=True), -16*(a-2)/3)
bt = {b:2*a-1, t:-2*(a-1)*(3*a-5)/D}
quadratic = 4*a*a-7*a+1
eq(match.subs(bt, simultaneous=True), -4*(a-1)**2*quadratic/(3*D))
gate = s.Matrix(rows+[[g3*a**j-g2*b**j for j in range(3)]]).det()
sextic = 6*a**6-82*a**5+347*a**4-580*a**3+405*a*a-120*a+12
eq(gate.subs(bt, simultaneous=True), -(a-1)**2*f*sextic/(48*D))
eq(s.rem(sextic, quadratic, a), (885-2039*a)/512)
assert s.gcd(sextic, quadratic) == 1
mod_coprime(sextic, quadratic, a)
print("nonzero-second-defect regular gates: coprime over Q and modulo 101")

H = b*b-4*b+2
eq(2*(Lg[2]-g3), b-1-(a-1)*(a-3)*t)
T = (b-1)/((a-1)*(a-3))
eq(2*g3.subs(t, T), -H+2*(b-1)/(a-3))
A = 3+2*(b-1)/H
sub = {a:A, t:T.subs(a, A)}
old = lambda p: p.subs(sub, simultaneous=True)
eq(s.Matrix.hstack(g, Lg)[:2, :].det(), (a-1)/4)
eq(old(s.Matrix.hstack(s.ones(3, 1), x, g).det()),
   b*b*(b*b-3*b+1)/H**2)
eq((b-A)*H, (b-2)*(b*b-5*b+2))
r = (b**3-6*b*b+12*b-4)/(b*b)
for y, value in zip(x, g):
    eq(old((y-b)*(y-r)-2*(1-b)*(1-r)*value))


def column(j):
    K = (X-b)*X**j
    return s.Matrix([s.cancel(p) for p in (-J(K, b), -mu(K, 1),
                               z*K.subs(X, 1)-mu(K, A))])


p, q, w = map(column, range(3))
dd, u, v = map(s.cancel, q-r*p)
eq(dd, old(d[2]))


def minor(col):
    n, den = s.cancel(s.Matrix.hstack(p, q, s.Matrix(col)).det()).as_numer_denom()
    assert s.degree(n, z) == 1
    assert s.denom(s.cancel((b*H)**5/den)).is_number
    return n


m0, m1, m2 = map(minor, (w, [b*dd, u, A*v],
                          [b*dd, u, v+z*u+(A-1-z)*dd]))
p1, p2 = s.resultant(m0, m1, z), s.resultant(m0, m2, z)
guard = b*b*(b-2)*(b-1)**3*(b*b-5*b+2)*H**3*(b*b-3*b+1)
ratio = s.cancel(s.gcd(p1, p2)/guard)
assert ratio.is_number and ratio != 0
mod_coprime(s.cancel(p1/guard), s.cancel(p2/guard), b)
print("exceptional resultant gcd:", s.factor(s.gcd(p1, p2)))
