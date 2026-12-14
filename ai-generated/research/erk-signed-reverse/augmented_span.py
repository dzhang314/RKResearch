"""Exact all-tree verification by graded spans over Q, not a modular rank test."""
from math import gcd


def verify_span(order, matrix, weights, denominator):
    """matrix = D A (sparse rows), weights = D b, denominator = D.

    At grade n each tree t contributes
        D^(n-1) ((t! / n) Phi_t(A), 1).
    Rational row operations preserve the full span, not individual scalings.
    """
    s = len(weights)

    def primitive(v):
        content = gcd(*v)
        return [a // content for a in v] if content > 1 else v

    def clear(v, w, j):
        # Both pivots are nonzero. Preserve the rational span of v and w.
        d = gcd(v[j], w[j])
        a, b = w[j] // d, v[j] // d
        return primitive([a*x-b*y for x, y in zip(v, w, strict=True)])

    def insert(basis, v):
        for j, w in basis.items():
            if v[j]:
                v = clear(v, w, j)
        if not any(v):
            return
        j = next(i for i, x in enumerate(v) if x)
        v = primitive(v)
        for i, w in basis.items():
            if w[j]:
                basis[i] = clear(w, v, j)
        basis[j] = v

    def branch(v, n):
        top = [n*sum(a*v[j] for j, a in row) for row in matrix]
        return primitive(top + [denominator*v[-1]])

    rooted, branches = [[]], [[]]
    for n in range(1, order+1):
        basis = {0: [1]*(s+1)} if n == 1 else {}
        for a in range(1, n):
            for u in rooted[a]:
                for w in branches[n-a]:
                    insert(basis, [x*y for x, y in zip(u, w, strict=True)])
        vectors = list(basis.values())
        if not vectors or any(n*sum(c*x for c,x in zip(weights, v[:s], strict=True))
                              != denominator*v[-1] for v in vectors):
            raise ValueError(f"rooted order condition failed at grade {n}")
        rooted.append(vectors)
        branches.append([branch(v, n) for v in vectors])
    return [len(rows) for rows in rooted[1:]]
