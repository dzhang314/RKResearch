"""Fixed-root symmetric remainder certificates for the singular q=2 tail."""

from math import isqrt


def run(p, expected):
    assert 132 % p and all(p % k for k in range(2,isqrt(p)+1))
    i5 = pow(5,-1,p)
    D = lambda x: (((((132*x-330)*x+300)*x-120)*x+20)*x-1) % p
    roots = [x for x in range(p) if D(x) == 0]
    assert len(roots) == 5 and all(x not in (0,1) and not D(1-x) for x in roots)
    a_prod,b_prod = 1,1
    g_count = 0
    for d in roots:
        # Horner remainder of K=(1-Y)D(Y) modulo
        # Y^2-d Y+d^2/5, exact even if it does not split over F_p.
        k0,k1 = 0,0
        for c in (-132,462,-630,420,-140,21,-1):
            k0,k1 = (c-k1*d*d*i5) % p,(k0+k1*d) % p
        guard = (k0*k0+d*k0*k1+d*d*i5*k1*k1) % p
        assert guard
        a_prod = a_prod*guard % p
        for e in [1,*roots]:
            if d == e:
                continue
            gate = (k0*(d-2*e)+k1*(2*d*d*i5-e*d)) % p
            assert gate
            b_prod = b_prod*gate % p
            g_count += 1
    assert g_count == 25 and (a_prod,b_prod) == expected
    print(f"EXACT {p}: 5 product guards, {g_count} fixed pairs; {(a_prod,b_prod)}")


run(479,(246,223))
run(1373,(666,450))
