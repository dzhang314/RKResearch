from math import ceil, isqrt
trials = 0
for L in range(10, 161):
    n0 = 2*L*L
    nstar = n0 + L - 1
    H = 2*L + 4
    C = lambda n: (n + L - 2)//(L-1)
    T = lambda n: n - C(n) - H
    assert C(n0) == 2*L + 3
    assert L*L + 3*L + H + C(n0) <= n0
    g = {n0: 0}
    low = None
    for n in range(n0, nstar + 2*L + 5):
        g[n+1] = g[n] + C(n)
        if n < nstar:
            continue
        assert 0 <= T(n) <= n-L+1 <= g[n] - g[n-L+1]
        current = g[n] - T(n)
        assert current >= g[n-L+1]
        assert low is None or current >= low
        low = current
        V = (L-1)*(2*L+7)
        assert (n+2) + V <= n+4*L*L+7*L
        assert (n0+L) + nstar + V <= n+4*L*L+7*L
        assert 2*L*L+L-1 < 4*L*L+7*L <= 5*L*L
        for p in (2*n+1, 2*n+2):
            assert p+2 < 2*n+4*L*L+7*L <= p+5*L*L
            for q in (p+5*L*L+1, p+5*L*L+2):
                assert isqrt((q-p-1)//5) >= L
        trials += 1
print("fixed-depth integer schedule checks",trials)
