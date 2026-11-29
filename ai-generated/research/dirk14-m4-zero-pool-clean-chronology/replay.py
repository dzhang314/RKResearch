"""Exact split-place checks. All polynomials in the two unknown slots are cleared first."""
from itertools import permutations

D = [1, -27, 225, -825, 1485, -1287, 429]
WANTED = {
    1361: ([228, 425, 610, 752, 937, 1134], 650,
           [1111, 732, 732, 729, 80], 944, [724, 625, 714, 831, 258], 1157, 1237),
    1237: ([184, 435, 507, 731, 803, 1054], 289,
           [344, 1093, 1093, 267, 591], 866, [609, 578, 749, 294, 370], 328, 1016),
}

def evalp(f, x, p):
    out = 0
    for c in f[::-1]:
        out = (out * x + c) % p
    return out

def gates(a, b, c):
    # F = 12 J[x(x-a)(x-b)], H = 60 J[x(x-a)(x-b)(x-c)].
    F = lambda x: 3*x**4 - 4*(a+b)*x**3 + 6*a*b*x**2
    H = lambda x: 12*x**5 - 15*(a+b+c)*x**4 + 20*(a*b+a*c+b*c)*x**3 - 30*a*b*c*x**2
    return [F(c), H(a), H(b), H(c), b*H(a)*F(b)-a*H(b)*F(a)]

def qring(p, d2, d1, d0):
    # F_p[X]/(d2 X^2+d1 X+d0), d2 a unit, roots may repeat.
    h0, h1 = -d0 * pow(d2, -1, p), -d1 * pow(d2, -1, p)
    class Q:
        def __init__(self, a, b=0):
            self.a, self.b = a % p, b % p
        @staticmethod
        def cast(x):
            return x if isinstance(x, Q) else Q(x)
        def __neg__(self):
            return Q(-self.a, -self.b)
        def __add__(self, other):
            z = Q.cast(other)
            return Q(self.a+z.a, self.b+z.b)
        __radd__ = __add__
        def __sub__(self, other):
            return self + (-Q.cast(other))
        def __rsub__(self, other):
            return Q.cast(other) + (-self)
        def __mul__(self, other):
            z = Q.cast(other)
            return Q(self.a*z.a+self.b*z.b*h0,
                     self.a*z.b+self.b*z.a+self.b*z.b*h1)
        __rmul__ = __mul__
        def __pow__(self, n):
            r = Q(1)
            for _ in range(n):
                r = r*self
            return r
        def scaled_norm(self):
            return (d2*self.a**2-d1*self.a*self.b+d0*self.b**2) % p
    return Q(0, 1)

def synthetic(f, root, p):
    desc = []
    t = 0
    for c in f[:0:-1]:
        t = (c+t*root) % p
        desc.append(t)
    assert (f[0]+t*root) % p == 0
    return list(reversed(desc))

def check(p, saved):
    roots = [i for i in range(p) if evalp(D, i, p) == 0]
    assert roots == saved[0] and 429 % p != 0
    d = lc = xoff = xdiag = 1
    cubic_prod, quadratic_prod = [1]*5, [1]*5
    for a, b in permutations(roots, 2):
        d0 = (a*a-4*a*b+b*b) % p
        assert d0
        d = d*d0 % p
        c = -a*b*(a+b)*pow(d0, -1, p) % p
        for i, z in enumerate(gates(a,b,c)):
            assert z % p
            cubic_prod[i] = cubic_prod[i]*z % p
    for b, c in permutations(roots, 2):
        d2, d1, d0 = (b+c)%p, (b*b-4*b*c)%p, b*b*c%p
        assert d2
        lc = lc*d2 % p
        a = qring(p,d2,d1,d0)
        assert (d2*a*a+d1*a+d0).a == (d2*a*a+d1*a+d0).b == 0
        for i, gate in enumerate(gates(a,b,c)):
            val = gate.scaled_norm()
            assert val
            quadratic_prod[i] = quadratic_prod[i]*val % p
    for t in roots:
        for chi in [0,*roots]:
            R = synthetic([0,*D], chi, p)
            z = sum(x*pow(t,j+1,p)*pow(j+1,-1,p) for j,x in enumerate(R)) % p
            assert z, (p,t,chi)
            if t == chi:
                xdiag = xdiag*z % p
            else:
                xoff = xoff*z % p
    result = (roots,d,cubic_prod,lc,quadratic_prod,xoff,xdiag)
    assert result == saved
    print(p, result)

if __name__ == "__main__":
    for p, expected in WANTED.items():
        check(p, expected)
