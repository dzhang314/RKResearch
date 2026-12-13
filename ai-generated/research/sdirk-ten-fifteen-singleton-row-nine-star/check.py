"""Exact arithmetic for the row-nine/nine-clock star single-label fork."""
if not __debug__:
    raise RuntimeError('Run without Python optimization')


def audit(p):
    assert p > 10 and all(p % n for n in range(2, p))

    def inv(x):
        return pow(x % p, -1, p)

    def val(coeffs, x):
        y = 0
        for c in reversed(coeffs):
            y = (x*y + c) % p
        return y

    L = [-inv(252), 5*inv(42), -5*inv(6), 20*inv(9), -5*inv(2), 1]
    nodes = [a for a in range(p) if val(L, a) == 0]
    assert len(nodes) == 5
    print('split prime', p)
    for a in nodes:
        r = [0]*5
        r[4] = 1
        for j in range(3, -1, -1):
            r[j] = (L[j+1]+a*r[j+1]) % p
        assert (L[0]+a*r[0]) % p == 0
        assert val(r, a)
        gamma = sum(c*inv(j+1) for j,c in enumerate(r))*inv(2*val(r,a)) % p
        assert gamma
        # In Y=1+X, kappa=0 means Y**2=4*Y-2, then Y**3=14*Y-8,
        # Y**4=48*Y-28.  Compute r(gamma*Y) = C+D*Y modulo kappa.
        C = r[0]-2*r[2]*gamma**2-8*r[3]*gamma**3-28*gamma**4
        D = r[1]*gamma+4*r[2]*gamma**2+14*r[3]*gamma**3+48*gamma**4
        R0, R1 = (C+D) % p, D % p
        guard = (R1+4*R0) % p
        assert R0 and guard
        v = (2-R1*inv(R0)) % p
        assert (v-6) % p
        print('  a=%4d gamma=%4d R0=%4d R1=%4d guard=%4d' %
              (a,gamma,R0,R1,guard))


for prime in (269, 1997):
    audit(prime)
print('PASS: R0 and R1+4*R0 nonzero at all ten split reductions.')
