"""Exact interpolation identities plus an exhaustive top-grade branch audit, not a tableau search."""
from collections import Counter

import sympy as sp


def zero(a):
    return all(sp.cancel(e) == 0 for e in a)


def scalar(a):
    return sp.cancel(a) == 0


u, v, z, m, x = sp.symbols("u v z m x")
p0, p1, q0, q1 = sp.symbols("p0 p1 q0 q1")
pts = (u, v, z)
V = sp.Matrix([[1, t, t**2] for t in pts])
weights = sp.Matrix([[
    sp.prod(-s for s in pts if s != t) / sp.prod(t - s for s in pts if s != t)
    for t in pts
]])
zero_row = sp.Matrix([[1, 0, 0]])
assert zero(weights * V - zero_row)
S = sp.eye(3)
S[2, :] = weights
T = sp.eye(3)
T[1, :] = sp.Matrix([[v / (v - u), -u / (v - u), 0]])
M = T * S
assert scalar(M.det() - (-u / (v - u)) * u * v / ((z - u) * (z - v)))
e1, e2, e3 = (sp.eye(3)[:, n] for n in range(3))
one = sp.ones(3, 1)
U = sp.Matrix(pts)
assert zero(M * one - one)
assert zero(M * U - u * e1)
assert zero(m * e3.T * M - m * weights)
b = m * weights
h = sp.Matrix([[v - z, z - u, u - v]])
assert scalar((h * one)[0]) and scalar((h * U)[0])
assert scalar((b * U)[0]) and scalar((b * U.multiply_elementwise(U))[0])
assert zero(b * sp.diag(*pts) - (b[2] * z / h[2]) * h)
assert zero((e3.T - e2.T) * M - (weights[2] / h[2]) * h)
assert zero(S.subs(z, 0) - sp.eye(3))

P = p0 * one + p1 * U
Q = q0 * one + q1 * U
s1 = S * P
s2 = S * Q
assert zero(S * P.multiply_elementwise(Q) - s1.multiply_elementwise(s2))
tdefect = T * (s1.multiply_elementwise(s2)) - (T * s1).multiply_elementwise(T * s2)
assert zero(tdefect - (-u * v * p1 * q1) * e2)
assert zero(m * e3.T * tdefect)
print("quadratic-cardinal, affine rows, nonzero-diagonal factors, weight transfer, phase-zero boundary: exact")
print("transformed invariant difference, kernel moments, product defects and disappearing ordinary read: exact")

# Canonical IDs in nondecreasing order, sorted by size. A tree is the multiset of
# children at its root. Build the exact unlabelled rooted-tree basis by size.
sizes = [1]
children = [()]
order_lists = {1: (0,)}


def forests(remaining, low, prefix=()):
    if remaining == 0:
        yield prefix
        return
    for k in range(low, len(sizes)):
        if sizes[k] > remaining:
            break
        yield from forests(remaining - sizes[k], k, prefix + (k,))


for n in range(2, 13):
    fs = list(forests(n - 1, 0))
    lo = len(sizes)
    order_lists[n] = range(lo, lo + len(fs))
    sizes.extend([n] * len(fs))
    children.extend(fs)
assert [len(order_lists[j]) for j in range(1, 13)] == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]
assert len(sizes) == 7813

# A direct affine product failure needs two nonconstant factors, each of grade
# at least five. An inherited possible error has an extra advance for its parent.
# The model is deliberately an upper bound on actual failures, not equality.
err = []
categories = Counter()
for i, (n, children_here) in enumerate(zip(sizes, children)):
    child_sizes = [sizes[j] for j in children_here]  # root factor grades, not subtree grades
    large = [k for k in child_sizes if k >= 5]
    root_error = len(large) >= 2
    if root_error:
        assert len(large) == 2 and max(large) <= 6  # quadratic S evaluation always pays
    inherited = [j for j in children_here if err[j]]
    support = set()
    if root_error:
        support.add("eJ")
        categories[n, "+".join(map(str, sorted(child_sizes)))] += 1
    if inherited:
        assert len(children_here) == 1 and n == 12 and err[inherited[0]] == {"eJ"}
        support.add("A'eJ")
        categories[n, "unary propagate"] += 1
    assert not root_error or not inherited
    assert n >= 11 or not support
    assert n != 11 or support <= {"eJ"}
    assert support <= {"eJ", "A'eJ"}
    err.append(support)

assert categories == Counter({(11, "5+5"): 45, (12, "5+6"): 180,
                              (12, "1+5+5"): 45, (12, "unary propagate"): 45})
for (n, key), count in sorted(categories.items()):
    print("order %d, %s: %d possible top-grade shapes" % (n, key, count))
print("all 7813 unlabelled rooted trees through order 12 covered; all other shapes have no defect")
