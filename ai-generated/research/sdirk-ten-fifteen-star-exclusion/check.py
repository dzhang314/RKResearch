"""Exact replay: all five Gauss nodes and the entire fourth-clock cubic."""
if not __debug__:
    raise RuntimeError("Run without Python optimization")


def det(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) + a[1]*(b[2]*c[0]-b[0]*c[2])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def quotient(p, cubic):
    """F_p[S]/cubic, ascending coefficients; all divisions checked on all roots."""
    relation = [-a*pow(cubic[3], -1, p) % p for a in cubic[:3]]

    class Q:
        def __init__(self, a, b=0, c=0):
            self.col = [a % p, b % p, c % p]

        def __add__(self, y):
            y = y if isinstance(y, Q) else Q(y)
            return Q(*(a+b for a, b in zip(self.col, y.col)))

        __radd__ = __add__

        def __neg__(self):
            return Q(*(-a for a in self.col))

        def __sub__(self, y):
            return self + (-y)

        def __rsub__(self, y):
            return (-self) + y

        def __mul__(self, y):
            y = y if isinstance(y, Q) else Q(y)
            z = [0]*5
            for i, a in enumerate(self.col):
                for j, b in enumerate(y.col):
                    z[i+j] += a*b
            for d in (4, 3):
                for j in range(3):
                    z[d-3+j] += z[d]*relation[j]
            return Q(*z[:3])

        __rmul__ = __mul__

        def inverse(self):
            a, b, c = self.col, (self*Q(0,1)).col, (self*Q(0,0,1)).col
            e = [1,0,0]
            y = Q(det(e,b,c), det(a,e,c), det(a,b,e))*pow(det(a,b,c), -1, p)
            assert (self*y).col == e
            return y

    return Q(0,1)


def check(p):
    assert p > 10 and all(p % i for i in range(2,p))

    def inv(x):
        return pow(x, -1, p)

    def value(f, x):
        y = 0
        for a in reversed(f):
            y = y*x+a
        return y % p if isinstance(y, int) else y

    def times_linear(f, a, b):
        return [(a*x+b*y) % p for x,y in zip(f+[0], [0]+f)]

    def J(f):
        c = [0]+[a*inv(i+1) for i,a in enumerate(f)]
        c[0] = -value(c, -1)
        return [(a-b) % p for a,b in zip(c, f+[0])]

    k = [1,2,-1]
    assert [(3*q) % p for q in J(k)] == [i % p for i in (-4,-3,6,-1)]
    L5 = [-inv(252), 5*inv(42), -5*inv(6), 20*inv(9), -5*inv(2), 1]
    nodes = [a for a in range(p) if value(L5,a) == 0]
    assert len(nodes) == 5
    for a in nodes:
        other = [c for c in nodes if c != a]
        r0 = [1]
        for c in other:
            r0 = times_linear(r0,-c,1)
        gamma = sum(c*inv(i+1) for i,c in enumerate(r0))*inv(2*value(r0,a)) % p
        b = (a*inv(gamma)-1) % p
        r = [1]
        for c in other:
            r = times_linear(r,gamma-c,gamma)
        assert value(J(r), b) == 0

        # Decompose 4r = 3 V J(k) - K k, with deg V <= 1 and deg K <= 2.
        R0, R1 = 0, 0
        for z in reversed(r):
            R0, R1 = (R1+z) % p, (R0+2*R1) % p
        V = [R1-2*R0, R0]
        assert value(V,6)
        f = [(3*y-4*z) % p for y,z in zip(times_linear(J(k),*V),r)]
        K = []
        for i in range(3):
            K.append(f[i])
            for j in range(3):
                f[i+j] = (f[i+j]-k[j]*K[i]) % p
        assert f == [0]*5

        m0,m1,m2 = [value(J([0]*i+k), b) for i in range(3)]
        n0,n1 = [value(J([0]*i+J(k)), b) for i in range(2)]
        e = value(J(J(J(k))), b)
        assert n0 and e
        half = inv(2)
        def t(s):
            return 3*half*s
        def H(s):
            return m2-(s+t(s))*m1+s*t(s)*m0
        def W(s):
            return e+2*n1-3*s*n0
        assert H(2*n1*inv(3*n0)) % p

        # Coefficients of W * divided difference of K, minus the row-five term.
        linear = [K[1],5*half*K[2]]
        first = times_linear(linear,e+2*n1,-3*n0)+[0]
        second = times_linear(K,2,-half)
        second[0] += 3*V[0]
        second[1] += 9*half*V[1]
        cubic = [(a-3*e*z) % p for a,z in zip(first,second)]
        assert cubic[3]
        s = quotient(p,cubic)
        assert value(cubic,s).col == [0,0,0]
        w = (n1*W(s)-3*e*(m2-s*m1))*(n0*W(s)+3*e*(s*m0-m1)).inverse()
        L5stage = 3*e*(t(s)-s)*W(s).inverse()
        L6 = (n1-t(s)*n0)*(w-s)*H(s).inverse()
        M6 = e*(w-s)*(w-t(s))*H(s).inverse()

        def row(x, L, M):
            z = 1+((6-x)*L+4*M)*inv(3)
            y = 3*L+4-x
            return y*z, 4*x-y*value(k,x), -4*x*z

        d = det(row(s,0,0),row(t(s),L5stage,0),row(w,L6,M6))
        d.inverse()
        print('p=%4d  a=%4d  gamma=%4d  cubic=%s  determinant=%s' %
              (p, a, gamma, cubic, d.col))


for prime in (313, 1997):
    check(prime)
print("PASS: fifth and sixth clocks forced; three-row determinant invertible on every cubic.")
