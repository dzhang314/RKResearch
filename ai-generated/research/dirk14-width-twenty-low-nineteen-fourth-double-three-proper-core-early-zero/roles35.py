#!/usr/bin/env python3
"""Fixed characteristic-107, 35-role, dual exact scalar determinant."""
from itertools import combinations, permutations
from math import comb

P = 107
Z = (0, 0)
O = (1, 0)
ROOTS = ((0, 0), (23, 0), (24, 0), (84, 0), (85, 0), (54, 9), (54, 98))


def c(n):
    return (n % P, 0)


def plus(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def neg(x):
    return (-x[0] % P, -x[1] % P)


def sub(x, y):
    return plus(x, neg(y))


def mul(x, y):
    a, b = x
    e, f = y
    return ((a * e + 2 * b * f) % P, (a * f + b * e) % P)


def inv(x):
    a, b = x
    n = (a * a - 2 * b * b) % P
    assert n, ("zero norm", x)
    r = pow(n, -1, P)
    return (a * r % P, -b * r % P)


def product(X, Y):
    out = [Z] * (len(X) + len(Y) - 1)
    for i, x in enumerate(X):
        for j, y in enumerate(Y):
            out[i + j] = plus(out[i + j], mul(x, y))
    return tuple(out)


def polynomial(roots):
    out = (O,)
    for root in roots:
        out = product(out, (neg(root), O))
    return out


def value(coeffs, x):
    ans = Z
    for a in reversed(coeffs):
        ans = plus(mul(ans, x), a)
    return ans


def integral(coeffs, shift=0):
    assert len(coeffs) + shift <= 7
    ans = Z
    for j, a in enumerate(coeffs):
        ans = plus(ans, mul(a, inv(c(j + shift + 1))))
    return ans


def monic_div(G, Q):
    assert Q[-1] == O
    work = list(G)
    m, n = len(G) - 1, len(Q) - 1
    ans = [Z] * (m - n + 1)
    for i in range(m - n, -1, -1):
        ans[i] = work[i + n]
        for j, a in enumerate(Q):
            work[i + j] = sub(work[i + j], mul(ans[i], a))
    assert not any(a != Z for a in work)
    return tuple(ans)


def contact(G, x):
    # One-root Horner division, separate from the monic division path.
    Q = [Z] * 7
    Q[-1] = G[-1]
    for i in range(5, -1, -1):
        Q[i] = plus(G[i + 1], mul(x, Q[i + 1]))
    assert plus(G[0], mul(x, Q[0])) == Z
    return integral(Q)


PERMS = tuple(permutations((0, 1, 2)))
SIGNS = tuple((-1) ** sum(p[i] > p[j] for i in range(3)
                         for j in range(i + 1, 3)) for p in PERMS)


def det3(A):
    d = Z
    for p, sign in zip(PERMS, SIGNS):
        term = mul(mul(A[0][p[0]], A[1][p[1]]), A[2][p[2]])
        d = plus(d, term if sign > 0 else neg(term))
    return d


def interpolate_moments(roots, contacts):
    A = []
    for i in range(3):
        j, k = [t for t in range(3) if t != i]
        y, z = roots[j], roots[k]
        A.append((mul(y, z), neg(plus(y, z)), O))
    d = det3(A)
    assert d != Z, roots
    out = []
    for col in range(3):
        B = [[contacts[roots[i]] if j == col else A[i][j]
              for j in range(3)] for i in range(3)]
        out.append(mul(det3(B), inv(d)))
    return tuple(out)


def encode(x):
    return f"{x[0]}:{x[1]}"


def main():
    assert pow(2, 53, P) == P - 1
    assert len(ROOTS) == len(set(ROOTS)) == 7
    # Standard coefficient formula for the degree-seven shifted Legendre.
    L = tuple((-1)**(7-k)*comb(7, k)*comb(7+k, k) for k in range(8))
    assert L[0] == -1 and sum(L) == 1 and 7 * L[7] == 24024
    G = tuple(mul(c(k * L[k]), inv(c(56))) for k in range(8))
    assert G[-1] == O and G == polynomial(ROOTS)
    der = tuple(mul(c(i), G[i]) for i in range(1, len(G)))
    assert all(value(der, root) != Z for root in ROOTS)
    contacts = {u: contact(G, u) for u in ROOTS}
    assert contacts[Z] == inv(c(28))
    print("p=107 z^2=2 full-squarefree-G roots=" +
          ",".join(encode(x) for x in ROOTS))
    print("singleton contacts=" + ",".join(encode(contacts[x]) for x in ROOTS))
    zeros = []
    count = 0
    for ids in combinations(range(7), 3):
        roots = tuple(ROOTS[i] for i in ids)
        W = monic_div(G, polynomial(roots))
        assert len(W) == 5 and W[-1] == O
        M = tuple(integral(W, i) for i in range(3))
        M_alt = interpolate_moments(roots, contacts)
        assert M == M_alt, (ids, M, M_alt)
        d = sub(mul(M[0], M[2]), mul(M[1], M[1]))
        tag = "-".join(map(str, ids))
        print(f"{tag} M=" + ",".join(map(encode, M)) + f" det={encode(d)}")
        if d == Z:
            zeros.append(tag)
        count += 1
    assert count == 35
    print(f"roles={count} dual-agreement={count} zero-count={len(zeros)}")
    print("zero-roles=" + (",".join(zeros) if zeros else "none"))
    print("OUTCOME " + ("RESIDUE SURVIVORS RETAINED" if zeros else "ALL DETERMINANTS NONZERO"))


if __name__ == "__main__":
    main()
