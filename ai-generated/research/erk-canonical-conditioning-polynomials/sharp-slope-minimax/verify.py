#!/usr/bin/env python3
"""Exact rational replay of routing and canonical lift algebra (not a smoothness test)."""
from fractions import Fraction as Q
from random import Random

rng = Random(314)
def sgn(x):
    return int(x > 0) - int(x < 0)

def vec(n, i=None, a=Q(0)):
    return [a if j == i else Q(0) for j in range(n)]

def solve(A, b, h, L, eps):
    n = len(b)
    K = []
    k = []
    for i in range(n):
        Z = [h*sum(A[i][j]*K[j][l] for j in range(i)) for l in range(n)]
        # S_i acts by the signed coordinate sum into coordinate i.
        K.append(vec(n, i, eps + L*sum(sgn(A[i][j])*Z[j] for j in range(i))))
        k.append(eps + h*L*sum(abs(A[i][j])*k[j] for j in range(i)))
        assert K[i] == vec(n, i, k[-1])
    out = [h*sum(b[i]*K[i][l] for i in range(n)) for l in range(n)]
    w = [Q(1)]*n
    W = Q(0)
    for r in range(n):
        W += (h*L)**r*sum(abs(b[i])*w[i] for i in range(n))
        w = [sum(abs(A[i][j])*w[j] for j in range(n)) for i in range(n)]
    assert not any(w)
    assert sum(map(abs, out)) == h*eps*W
    return K, out

def lift(A, b, K):
    # Add a stage invisible to the output, then split each class into
    # two signed clones. All operations remain explicit.
    n = len(b)
    invisible_row = [Q(rng.randint(-4, 4), 3) for _ in range(n)]
    B = [row + [Q(0)] for row in A] + [invisible_row + [Q(0)]]
    d = b + [Q(0)]
    H = K + [[Q(rng.randint(-5, 5), 7) for _ in range(n)]]
    for i in range(n):
        assert B[i][-1] == d[-1] == 0
    assert [sum(d[i]*H[i][l] for i in range(n+1)) for l in range(n)] == [
        sum(b[i]*K[i][l] for i in range(n)) for l in range(n)]

    N = 2*(n+1)
    C = [[Q(0)]*N for _ in range(N)]
    e = [Q(0)]*N
    for i in range(n+1):
        e[2*i] = 2*d[i]
        e[2*i+1] = -d[i]
        for alpha in range(2):
            for j in range(i):
                r = Q(rng.randint(-3, 4))
                C[2*i+alpha][2*j] = r*B[i][j]
                C[2*i+alpha][2*j+1] = (1-r)*B[i][j]
    assert all(C[i][j] == 0 for i in range(N) for j in range(i,N))
    for i in range(N):
        for j in range(n+1):
            assert C[i][2*j]+C[i][2*j+1] == B[i//2][j]
        for l in range(n):
            assert sum(C[i][j]*H[j//2][l] for j in range(N)) == sum(
                B[i//2][j]*H[j][l] for j in range(n+1))
    assert all(e[2*i]+e[2*i+1] == d[i] for i in range(n+1))
    assert [sum(e[i]*H[i//2][l] for i in range(N)) for l in range(n)] == [
        sum(d[i]*H[i][l] for i in range(n+1)) for l in range(n)]

trials=0
for n in range(1, 9):
    for _ in range(12):
        A = [[Q(rng.randint(-7,7),rng.randint(1,7)) if j<i else Q(0)
              for j in range(n)] for i in range(n)]
        b = [Q(rng.randint(-7,7),rng.randint(1,7)) for _ in range(n)]
        h, L, eps = Q(3,7), Q(5,9), Q(2,11)
        K, out = solve(A,b,h,L,eps)
        lift(A,b,K)
        trials+=1
print(f"PASS: {trials} signed rational tableaux, exact s-coordinate slope routing equals W;")
print(f"      {trials} visible restrictions and signed two-clone lifts satisfy all identities.")
