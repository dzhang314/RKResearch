"""Exact ordinary-tree replay for the selective-unit-pin two-order lift."""
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, prod


def inv(A, M):
    n = len(A)
    B = [[Fraction(x) for x in r] + [Fraction(i == j) for j in range(n)]
         for i, r in enumerate(A)]
    for i in range(n):
        j = next(j for j in range(i, n) if B[j][i])
        B[i], B[j] = B[j], B[i]
        d = B[i][i]
        B[i] = [x / d for x in B[i]]
        for j in range(n):
            if j != i and B[j][i]:
                c = B[j][i]
                B[j] = [x - c*y for x, y in zip(B[j], B[i])]
    return [[x.numerator * pow(x.denominator, -1, M) % M for x in r[n:]] for r in B]


def act(A, v, M):
    return [sum(a*x for a, x in zip(r, v)) % M for r in A]


def mul_linear(f, y, M):
    g = [0] * (len(f)+1)
    for i, v in enumerate(f):
        g[i] = (g[i] - v*y) % M
        g[i+1] = (g[i+1] + v) % M
    return g


def ev(f, x, M):
    r = 0
    for v in reversed(f):
        r = (x*r + v) % M
    return r


def lift(A0, b0, t, M, split):
    I = lambda n: pow(n, -1, M)
    d = (t-1)//2
    a = t-d-1
    nodes = [-2*i % M for i in range(t+1)]
    assert len(set(nodes)) == t+1
    V = inv([[pow(x, j, M) for x in nodes] for j in range(t+1)], M)
    low = [I(j+1) for j in range(t)]
    for mu in ([0] if split else range(M)):
        beta = act(V, low + [mu], M)
        if split or (all(gcd(w, M) == 1 for w in beta[:a])
                     and gcd((t+1)*mu-1, M) == 1):
            break
    else:
        raise AssertionError(("mu", t, M))
    X, W, pivot = [], [], {}
    for k in (*range(a, t+1), *reversed(range(a))):
        if split and k < a:
            X.append(nodes[k])
            W.append((beta[k]-1) % M)
        if k < a:
            pivot[k] = len(X)
        X.append(nodes[k])
        W.append(1 if split and k < a else beta[k])
    N = len(W)
    P = [[1]]
    for j in range(a):
        P.append(mul_linear(P[-1], nodes[j], M))
    S = [[0]*N for _ in X]
    cached = {}
    for i, (x, w) in enumerate(zip(X, W)):
        K = [k for k in range(a) if nodes[k] != x and pivot[k] > i]
        assert K == list(range(len(K)))
        if not K:
            continue
        l = len(K)
        if l not in cached:
            cached[l] = inv([[ev(P[j], nodes[k], M) for k in K] for j in K], M)
        target = [-w*ev(P[j+1], x, M)*I(j+1) % M for j in K]
        for k, v in zip(K, act(cached[l], target, M)):
            S[pivot[k]][i] = v*I(W[pivot[k]]) % M
    assert all(not any(r[i:]) for i, r in enumerate(S))
    for j in range(a):
        for i, x in enumerate(X):
            assert (sum(W[k]*ev(P[j], X[k], M)*S[k][i] for k in range(N))
                    + W[i]*ev(P[j+1], x, M)*I(j+1)) % M == 0
    B = [[(v + (i == j)) % M for j, v in enumerate(r)] for i, r in enumerate(S)]
    h = []
    for j in range(a):
        rem = [0]*j + [1]
        G = [0]*(j+2)
        for k in reversed(range(j+1)):
            c = rem[k]
            for i, v in enumerate(P[k]):
                rem[i] = (rem[i]-c*v) % M
                G[i] += c*v
            for i, v in enumerate(P[k+1]):
                G[i] -= c*v*I(k+1)
        assert not any(rem)
        clear = [-v % M for v in G]
        clear[0] = (clear[0]+I(j+1)) % M
        clear[-1] = (clear[-1]-I(j+1)) % M
        assert not any(clear[j:])
        h.append(clear[:j])

    c0 = [sum(r) % M for r in A0]
    H = inv([[I(i+j+1) for i in range(d)] for j in range(d)], M)
    V = inv([[W[pivot[k]]*pow(nodes[k], j, M) % M for k in range(a)]
             for j in range(a)], M)
    U = [[0]*len(b0) for _ in X]
    for col, (w0, z) in enumerate(zip(b0, c0)):
        f = act(H, [w0*pow(z, j, M) % M for j in range(d)], M)
        y = act(B, [ev(f, x, M) for x in X], M)
        u = [(sum(c*pow(x, j+1, M)*I(j+1) for j, c in enumerate(f)) - v) % M
             for x, v in zip(X, y)]
        miss = [(w0 * ev(h[j], z, M)-sum(w*pow(x,j,M)*v for w,x,v in zip(W,X,u))) % M
                for j in range(a)]
        for k, v in enumerate(act(V, miss, M)):
            u[pivot[k]] = (u[pivot[k]]+v) % M
        for i, v in enumerate(u):
            U[i][col] = v
    A = [r + [0]*N for r in A0] + [u + v for u, v in zip(U, B)]
    assert [sum(r) % M for r in A[len(b0):]] == X
    assert all(r[i] == 1 and not any(r[i+1:]) for i,r in enumerate(A))
    return A, [0]*len(b0)+W, (sum(gcd(w,M)!=1 for w in beta[a:]),
                               sum(gcd(w,M)!=1 for w in beta[:a]))


def trees(p):
    bank = [(1, ())]
    for n in range(2, p+1):
        def forest(left, lo):
            if left == 0:
                yield ()
            else:
                for j in range(lo, len(bank)):
                    m, t = bank[j]
                    if m > left:
                        break
                    for tail in forest(left-m, j):
                        yield (t, *tail)
        bank.extend([(n, t) for t in forest(n-1, 0)])
    return bank


@lru_cache(None)
def tf(t):
    return (1+sum(tf(u)[0] for u in t),
            (1+sum(tf(u)[0] for u in t))*prod(tf(u)[1] for u in t))


def ordinary(A, b, p, M):
    c = [sum(row) % M for row in A]
    compact = [[(j, v) for j, v in enumerate(row) if v] for row in A]

    @lru_cache(None)
    def phi(t):
        child = [phi(u) for u in t]
        return [prod(sum(v*vec[j] for j,v in row) for vec in child) % M for row in compact]

    bank = trees(p)
    for _, t in bank:
        assert tf(t)[1]*sum(w*v for w,v in zip(b,phi(t))) % M == 1, (M,p,t)
    assert ((p+1)*sum(w*pow(x,p,M) for w,x in zip(b,c))-1) % M != 0
    return len(bank)


def run(M, p, split):
    assert gcd(M, factorial(p)) == 1
    if p % 2:
        A,b,start = [[1]],[1],1
    else:
        A,b,start = [[1,0],[M-1,1]],[pow(2,-1,M)]*2,2
    checked = ordinary(A,b,start,M)
    head = pins = 0
    for t in range(start+2,p+1,2):
        A,b,(z,v) = lift(A,b,t,M,split)
        head += z
        pins += v
        checked += ordinary(A,b,t,M)
    n = p//2
    expected = ((3*n*n+7*n)//2+1 if p%2 else (3*n*n+5*n-4)//2) if split else (
                n*n + (3*n+1 if p%2 else 2*n-1))
    assert len(b) == expected
    return M,p,split,len(b),checked,head,pins


if __name__ == "__main__":
    receipts = [
        (5, 4, False, 7, 10, 2, 0),
        (7, 6, False, 14, 47, 0, 0),
        (11, 9, False, 29, 593, 3, 0),
        (11, 10, False, 34, 1452, 3, 0),
        (35, 4, True, 9, 10, 2, 0),
        (37, 3, True, 6, 5, 0, 1),
        (49, 6, True, 19, 47, 0, 0),
        (169, 6, True, 19, 47, 3, 1),
        (289, 7, True, 25, 107, 1, 2),
        (121, 9, True, 39, 593, 3, 0),
        (13, 6, False, 14, 47, 1, 0),
        (121, 9, False, 29, 593, 3, 0),
        (143, 10, False, 34, 1452, 7, 0),
    ]
    for expected in receipts:
        result = run(*expected[:3])
        assert result == expected
        print(result, flush=True)
    print("all selective-pin roles", len(receipts), sum(r[4] for r in receipts))
