#!/usr/bin/env python3
"""Held local identity check: exact quartic-marker place, reciprocal r, p=61."""
import resource

resource.setrlimit(resource.RLIMIT_CPU, (2, 3))
resource.setrlimit(resource.RLIMIT_AS, (128 << 20, 128 << 20))
p = 61

def iv(a):
    assert a % p
    return pow(a, -1, p)

class P:
    def __init__(self, x):
        a = x.a if isinstance(x, P) else ((x,) if isinstance(x, int) else tuple(x))
        assert len(a) <= 11
        b = [z % p for z in a]
        while b and not b[-1]:
            b.pop()
        self.a = tuple(b)

    def __getitem__(self, i):
        return self.a[i] if i < len(self.a) else 0

    def __add__(self, y):
        y = P(y)
        return P(self[i] + y[i] for i in range(max(len(self.a), len(y.a))))

    __radd__ = __add__

    def __neg__(self):
        return P(-z for z in self.a)

    def __sub__(self, y):
        return self + (-P(y))

    def __rsub__(self, y):
        return P(y) + (-self)

    def __mul__(self, y):
        y = P(y)
        if not self.a or not y.a:
            return P(0)
        z = [0] * (len(self.a) + len(y.a) - 1)
        for i, a in enumerate(self.a):
            for j, b in enumerate(y.a):
                z[i+j] += a*b
        return P(z)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert 0 <= n <= 5
        y = P(1)
        for _ in range(n):
            y = y*self
        return y

    def __truediv__(self, a):
        return self*iv(a)

    def __eq__(self, y):
        return self.a == P(y).a

    def __call__(self, a):
        y = 0
        for z in reversed(self.a):
            y = (y*a + z) % p
        return y

    def qrem(self, d):
        assert d.a and d.a[-1] == 1
        if len(self.a) < len(d.a):
            return P(0), self
        a = list(self.a)
        n = len(d.a)-1
        q = [0]*(len(a)-n)
        for i in reversed(range(len(q))):
            q[i] = a[i+n] % p
            for j, z in enumerate(d.a):
                a[i+j] = (a[i+j] - q[i]*z) % p
        assert not any(a[n:])
        return P(q), P(a[:n])

    def __mod__(self, d):
        return self.qrem(d)[1]

    def quo(self, d):
        q, r = self.qrem(d)
        assert r == 0 and q*d == self
        return q

def d5(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1

def det(a, b):
    return (a[0]*b[1]-a[1]*b[0]) % p

def solve(a, b, rhs, expected):
    d = det(a, b)
    assert d == expected != 0
    s, t = det(rhs, b)*iv(d) % p, det(a, rhs)*iv(d) % p
    assert s*a+t*b == rhs
    return s, t

def irreducible_monic_quadratic(f, disc):
    assert len(f.a) == 3 and f[2] == 1
    assert (f[1]**2-4*f[0]) % p == disc and pow(disc, 30, p) == p-1

def main():
    X = P((0, 1))
    t, x = 7, 13
    assert x == 2*t-1 and (33*x**4-30*x*x+5) % p == 0
    assert 2*(132*x**3-60*x) % p == 46
    A, B = d5(2*t) % p, d5(t) % p
    assert (A, B) == (42, 0)
    f = X**2*(2-X)
    hq = (4752*t**5-5280*t**4+1800*t**3-240*t*t+1) % p
    kap = 528*t**5*iv(3*A) % p
    h2overs = (2*hq+1056*t**5) % p
    alpha = 4*h2overs*iv(A) % p
    assert (hq, kap, h2overs, alpha) == (8, 15, 14, 42)
    H = 2+(3-40*t)*X-2*hq*X**2-528*t**5*X**3-3*A*kap*f
    Q = -H/h2overs
    Jh = P(-alpha)
    assert Q.a == (26, 59, 1) and Q(7) == Q(56) == 0
    assert Q(0)*Q(1)*Q(2) % p
    j, e, Q2 = Q[0], -Q[1] % p, Q(2)
    xi, gamma = (e-2)*iv(j) % p, (20-8*e+3*j) % p
    D = -3*X+(16*B-5*A)*iv(A)+12*kap*(X-1)
    m = P(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
    P0 = -4*d5(t*X)/(3*A)
    zeta = -(D(2)+alpha*gamma*xi*iv(4))*iv(alpha*(1-2*xi)) % p
    lead = D[1]                       # a = alpha/r reduces to zero
    pi = alpha*(gamma*iv(4)-2*zeta)*iv(lead) % p
    chi = (1-3*j*iv(2*pi)) % p
    ellD = (2*zeta-2*chi*iv(3)-3*e+3*j*iv(2)+14*iv(3)) % p
    ell = Q2*iv(ellD) % p
    assert (j, e, Q2, xi, gamma, zeta, lead, pi, chi, ellD, ell) == (
        26, 2, 26, 0, 21, 41, 55, 34, 16, 48, 59)
    assert D.a == (59, 55) and m.a == (50, 57, 15)
    assert P0.a == (1, 43, 24, 7, 1, 46)
    T = X**2-(2+xi*pi)*X+pi
    Z = zeta*(X-2)+gamma*iv(4)
    assert T.a == (34, 59, 1) and Z.a == (30, 41)
    irreducible_monic_quadratic(T, 51)
    assert (Q % T).a == (53,) and Jh.a == (19,)
    assert D.a[-1] and Z.a[-1]
    assert X*D-Jh*Z == lead*T

    L1, L2 = -3*X/2, X-2
    R0 = f-4*(X-1)*Q/Q2
    R1 = ((X-1)*(-3*X*(3*X-7)/2
          + Q*(P(-3)/Q2+(P(15)/2+P(3*(4-e))/Q2)*(X-2)/Q2))).quo(X-2)/3
    R2 = (X-1)*(3*X-7+Q/Q2)/3
    assert [(r % T).a for r in (R0, R1, R2)] == [(41, 54), (60, 33), (31, 58)]
    vz = (f*Z+X*(X-1)*Q) % T
    v0, v1 = solve(Z % T, X*Z % T, vz, 2)
    V = v0+v1*X
    W = (P0-m*V) % T
    assert V.a == (18, 11) and W.a == (33, 60)
    rhs = (V*V-V*R0) % T
    col1, col2 = (V*R1+L1*W) % T, (V*R2+L2*W) % T
    assert (rhs.a, col1.a, col2.a) == ((52, 40), (33, 12), (1, 10))
    k, u = solve(col1, col2, rhs, 13)
    assert (k,u) == (51,16)
    R, q = R0+k*R1+u*R2, k*L1+u*L2

    KV = (14-3*X**2-3*X)/12+((X-1)*((3*X-7)*Q2+Q)).quo(X-2)/(3*Q2)
    Mp = 4*(X-1)/5-ell*(X-2)
    M0 = (4*zeta*iv(5)-chi*ell)*(X-2)+(gamma+2-e)*iv(5)
    Lc = M0-chi*Mp
    E0 = 2*X*(X-2)+12*ell*KV
    Ep = 4*ell*X**2/Q2+Jh*Mp
    LB = (4*ell*X**2*D/Q2-E0*Jh).quo(T)
    assert (KV.a, Lc.a, Ep.a, LB.a) == ((51,59,33), (49,20), (43,41,56), (13,30))
    B10 = 3*j*Ep+pi*Lc*LB
    assert B10.a == (2,42,2)
    b = B10/2
    irreducible_monic_quadratic(b, 10)
    Dg, Cp = 3*j*T+pi*D*Lc, E0+D*Mp
    Hg, Hp = f*Dg+pi*Lc*(X-1)*Q*Jh, f*Cp+(X-1)*Q*Ep
    assert Cp*Hg-Dg*Hp == -(X-1)*Q*T*B10
    assert [(a % b).a for a in (P0,m,q,R,Dg,Hg)] == [
        (52,42), (35,47), (29,31), (40,6), (28,1), (59,50)]
    sq = Hg**2-Hg*Dg*R-q*Dg*(P0*Dg-m*Hg)
    assert (sq % b).a == (8,38)
    print("p61 quartic place t=7 simple derivative 46; A 42; reciprocal h2/s 14")
    print("old safe Z norm 2, square determinant 13, k/u 51/16")
    print("true B10 degree 2 leader 2, monic (1,21,1), discriminant nonsquare 10")
    print("undivided original square remainder (8,38); no common geometric root")

if __name__ == "__main__":
    main()
