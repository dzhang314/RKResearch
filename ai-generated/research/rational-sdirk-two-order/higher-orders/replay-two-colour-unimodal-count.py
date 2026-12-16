from math import isqrt
cases = 0
for p in (1600, 1601, 1602, 1700, 1801, 2112, 3591, 15000, 32767, 100000, 100001):
    n0, ns, N = 392, 401, (p-392)//2
    r = 2*N + (2 if p % 2 == 0 else 1)
    L=lambda n:isqrt(min(n,p-2*n)//2)-4
    C=lambda n:(n+L(n)-3)//(L(n)-2)
    H=lambda n:2*L(n)+4
    P=lambda n:2*(L(n)+1)*(n>n0 and L(n)>L(n-1))
    assert p-r in (390,392)
    assert L(n0)==L(ns-1)==10
    assert C(n0)+H(n0)+130<=n0
    assert all(abs(L(n+1)-L(n))<=1 for n in range(n0,N))
    pp, cp={n0:0},{n0:0}
    for n in range(n0,N+1):
        pp[n+1]=pp[n]+P(n)
        cp[n+1]=cp[n]+C(n)
    endpoint=None
    for n in range(n0,N+1):
        l=L(n)
        future=min(N,n+l)
        extra=pp[future+1]-pp[n+1]
        assert extra<=2*(l+2)
        if n < ns:
            assert n+2+ns+n+l+l*(2*l+9)+extra<=p
            assert 3*n+1<=p
            continue
        t=n-C(n)-H(n)-P(n)
        assert 0<=t<=n-l+1<=cp[n]-cp[n-l+1]
        new_endpoint=cp[n]-t
        assert endpoint is None or new_endpoint>=endpoint
        endpoint=new_endpoint
        assert 2*n+4*l+7<=2*n+2*l*l+12*l+6<=p
        if P(n):
            assert H(n-1)==2+2*l
        else:
            assert H(n-1)>=H(n)
        cases+=1
print("unimodal taper budgets",cases)
