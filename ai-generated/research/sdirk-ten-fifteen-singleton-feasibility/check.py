"""Exact Gaussian diagonal check and one real three-row pilot.

No dependencies beyond Python 3.8+. This is not an existence proof for
a tableau, not a generic seven-clock exclusion, and not a Lean certificate.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions are required")


def mul(p, q):
    a = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i + j] += x * y
    return a


def rem(p, q):
    p = p[:]
    for j in range(len(p) - 1, len(q) - 2, -1):
        a = p[j] / q[-1]
        for k in range(len(q)):
            p[j - len(q) + 1 + k] -= a * q[k]
    return p[:len(q) - 1]


# In y=2x-1, L5 is a constant times y*r. Its cardinal at t
# is (L5(y)-L5(t))/(y-t)/L5'(t); the cardinal integral numerator
# is t^4-7*t^2/9+64/945 for the measure dy/2.
r = [F(5, 21), F(0), F(-10, 9), F(0), F(1)]
ell = [F(0)] + r
deriv = [i * c for i, c in enumerate(ell[1:], 1)]
numer = [sum(ell[k] / (k - j) for k in range(j + 1, 6)
             if (k - j) % 2) for j in range(5)]
assert numer == [F(64, 945), 0, F(-7, 9), 0, 1]
assert all(sum(ell[k] / (k + m + 1) for k in range(6)
               if (k + m) % 2 == 0) == 0 for m in range(5))
gamma_poly = [F(32, 225), F(0), F(-469, 7200), F(0), F(-7, 160)]
check = mul(deriv, gamma_poly)
for i, n in enumerate(numer):
    check[i] -= n / 2
assert not any(rem(check, ell))
assert rem(gamma_poly, r) == [F(1099, 7200), 0, F(-91, 800), 0]
print("Gauss half-weight: 32/225 at center; 1099/7200 - 91*y^2/800 off center")


class I:
    """Closed rational interval, no floating-point arithmetic."""

    def __init__(self, lo, hi=None):
        if isinstance(lo, I):
            self.lo, self.hi = lo.lo, lo.hi
        else:
            self.lo, self.hi = F(lo), F(lo if hi is None else hi)
            assert self.lo <= self.hi

    def __add__(self, that):
        that = I(that)
        return I(self.lo + that.lo, self.hi + that.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, that):
        return self + -I(that)

    def __rsub__(self, that):
        return I(that) - self

    def __mul__(self, that):
        that = I(that)
        a = [x * y for x in (self.lo, self.hi) for y in (that.lo, that.hi)]
        return I(min(a), max(a))

    __rmul__ = __mul__

    def __truediv__(self, that):
        that = I(that)
        assert that.sign() != 0
        return self * I(1 / that.hi, 1 / that.lo)

    def __rtruediv__(self, that):
        return I(that) / self

    def __pow__(self, n):
        assert n >= 0
        a = I(1)
        for _ in range(n):
            a *= self
        return a

    def sign(self):
        return int(self.lo > 0) - int(self.hi < 0)


ga = F(32, 225)
lag = 1 / ga - 2
mu, nu = F(10, 9), F(5, 21)


def Y(x):
    return 2 * ga * (1 + x) - 1


def r_eval(y):
    return y**4 - mu*y*y + nu


def k(x):
    return 1 + 2*x - x*x


def coeffs(u):
    squares = [Y(x)**2 for x in (0, u, 2 - u)]
    a, b, c = squares
    S1, S2, S3 = a + b + c, a*b + a*c + b*c, a*b*c
    return -mu*nu + nu*S1 - S3, mu*mu - nu - mu*S1 + S2


def eq(u):
    n, d = coeffs(u)
    return 5*n + 3*d


lo, hi = F("-0.883767680"), F("-0.883767679")
assert eq(lo)*eq(hi) < 0
u = I(lo, hi)
_, scale = coeffs(u)
assert scale.sign()
xs = [I(0), u, 2 - u]
ys = [I(Y(x)) for x in xs]
ze = k(u)
assert ze.sign() and (ze - 1).sign()
n2 = (ys[1]**2 + ys[2]**2 - mu)/ze
q = (r_eval(ys[1])/ze - r_eval(ys[0]) - n2*(ys[1]**2 - ys[0]**2))/(ze - 1)
n0 = r_eval(ys[0]) - n2*ys[0]**2 - q
assert q.sign()
xall = xs + [lag, lag-u, lag-(2-u), lag/2]
yall = [I(Y(x)) for x in xall]
for j, y in enumerate(yall):
    assert r_eval(y).sign()
    assert ((n0+n2*y*y)**2 + 4*q*r_eval(y)).sign() == 1
    for y2 in yall[:j]:
        assert (y-y2).sign()


def s_delta(x, z):
    # For the star opening, delta=z-k(x); use (13).
    sx = (z-k(x))/2
    sx2 = (2*(x-1)*sx + x*(z/ze-1))/3
    return x*z/ze - x - 2*sx + sx2


signs = []
for j, x in enumerate(xall):
    z = -s_delta(x, 0)/(s_delta(x, 1)-s_delta(x, 0))
    if j >= 3:
        # No pair at one of the three reflected clocks or at the center
        # can pass the fourth-row test.
        y = Y(x)
        p = q*z*z + (n0+n2*y*y)*z - r_eval(y)
        signs.append(p.sign())
        assert p.sign()

print("Pilot: bracket", lo, hi, "contains a star quartic root")
print("Pilot: seven distinct real abscissae, two distinct nonzero defects at each")
print("Pilot: fourth-row rejections at three reflected clocks and center:", signs)
