"""Check the two quadratic tests for a star returning to its graph at row 6."""

if not __debug__:
    raise RuntimeError("Run without Python optimization")


def check(p):
    assert p > 10 and all(p % i for i in range(2, p))

    def inv(x):
        return pow(x % p, -1, p)

    def value(f, x):
        return sum(a * pow(x, i, p) for i, a in enumerate(f)) % p

    def roots_polynomial(roots):
        f = [1]
        for a in roots:
            f = [(x-a*y) % p for x, y in zip([0]+f, f+[0])]
        return f

    L5 = [-inv(252), 5*inv(42), -5*inv(6), 20*inv(9), -5*inv(2), 1]
    nodes = [a for a in range(p) if value(L5, a) == 0]
    assert len(nodes) == 5
    for a in nodes:
        other = [c for c in nodes if c != a]
        r0 = roots_polynomial(other)
        gamma = sum(c*inv(i+1) for i, c in enumerate(r0))*inv(2*value(r0,a)) % p
        assert gamma
        b = (a*inv(gamma)-1) % p

        # r(X) = product of gamma*(1+X)-c, reduced by X^2 = 2X+1.
        R0, R1 = 1, 0
        for c in other:
            R0, R1 = ((gamma-c)*R0+gamma*R1) % p, (gamma*R0+(3*gamma-c)*R1) % p
        v = (2-R1*inv(R0)) % p
        assert (v-6) % p

        def moment(i):
            return ((pow(b,i+1,p)-(-1)**(i+1))*inv(i+1)-pow(b,i,p)) % p

        m, n, o = [(moment(i)+2*moment(i+1)-moment(i+2)) % p for i in range(3)]
        assert m and (n*n-m*o) % p

        # F = 3*m*s^2 - 5*n*s + 2*o, G = 2*m*(4*s-3*v+2) - (v-6)*(4-s)*(n-m*s)
        f = [2*o, -5*n, 3*m]
        g = [2*m*(2-3*v)-4*n*(v-6), 8*m+(v-6)*(n+4*m), -m*(v-6)]
        # Resultant of two quadratics in ascending powers of s.
        def minor(i, j):
            return f[i]*g[j] - f[j]*g[i]

        resultant = (minor(0,2)**2-minor(0,1)*minor(1,2)) % p
        assert resultant
        print('prime %4d  a=%4d  gamma=%4d  v=%4d  m=%4d  resultant=%4d' %
              (p, a, gamma, v, m, resultant))


for prime in (313, 1997):
    check(prime)
print('PASS: no simultaneous root of the two quadratics in any of the ten reductions.')
