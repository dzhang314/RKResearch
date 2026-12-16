from math import isqrt

checks = 0
for p in (5400, 5401, 5402, 5521, 6400, 6401, 8200, 10000, 12345, 32767, 100000, 100001):
    n0, nstar, N = 1600, 1609, (p-1600)//2
    r = 2*N + (2 if p % 2 == 0 else 1)
    assert p-r in (1598, 1600)
    D = lambda n: isqrt(min(n, p-2*n)//16)
    C = lambda n: (n+D(n)-3)//(D(n)-2)
    P = lambda n: (2*(D(n)+1) if n > n0 and D(n) > D(n-1) else 0)
    H = lambda n: 2*D(n)+4
    T = lambda n: n-C(n)-H(n)-P(n)
    assert D(n0)==D(nstar-1)==10
    assert C(n0)+H(n0)+130<=n0
    pref={n0:0}
    endpoint=None
    for n in range(n0, N+1):
        L = D(n)
        pref[n+1] = pref[n]+C(n)
        assert L>=10
        if n > n0:
            assert abs(L-D(n-1))<=1
            if P(n):
                assert H(n-1) == 2+2*L
            else:
                assert H(n-1)>=H(n)
        if n < nstar:
            assert n+2+nstar+n+L+L*53<=p
            assert 3*n+1<=p
            continue
        a=max(n0,n-L+1); b=min(N,n+L)
        assert L-1<=D(a)<=L+1 and L-1<=D(b)<=L+1
        assert 0<=T(n)<=n-L+1<=pref[n]-pref[n-L+1]
        assert endpoint is None or pref[n]-T(n)>=endpoint
        endpoint=pref[n]-T(n)
        assert 2*n+4*L+7<=2*n+6*L*L<=p
        assert 2*n+4*L*L+14*L+2<=2*n+6*L*L
        checks+=1
print("tapered clock/capacity integer indices",checks)
