from itertools import combinations, permutations

p = 113
roots = (7, 21, 57, 93, 107)
D5 = (-1, 20, -120, 300, -330, 132)


def ev(a, x):
    y = 0
    for t in reversed(a):
        y = (y*x + t) % p
    return y


def hull(R):
    a = [0, 1]
    for x in R:
        a = [(u - x*v) % p for u, v in zip([0]+a, a+[0])]
    return a


def integral(a):
    return [0] + [v*pow(i, -1, p) % p for i, v in enumerate(a, 1)]


assert D5[-1] % p and all(
    ev(D5, x) == 0 and ev([i*D5[i] for i in range(1, 6)], x)
    for x in roots
)
F = integral(hull(roots))
L = {x: ev(F, x) for x in roots}
assert all(L.values())
T = {
    (x, t): ev(integral(hull(y for y in roots if y != t)), x)
    * pow(L[x], -1, p) % p
    for x in roots for t in roots
}


def det(a):
    ans = 1
    for j in range(len(a)):
        r = next((r for r in range(j, len(a)) if a[r][j] % p), None)
        if r is None:
            return 0
        if r != j:
            a[j], a[r] = a[r], a[j]
            ans = -ans
        d = a[j][j] % p
        ans = ans*d % p
        for r in range(j+1, len(a)):
            q = a[r][j]*pow(d, -1, p) % p
            a[r] = [(x-q*y) % p for x, y in zip(a[r], a[j])]
    return ans


def value(role):
    q1, q2, c, e, u, v = role
    a = [[q1**k*pow(k, -1, p) % p for k in (2, 3, 4)] + [0, 0, 0]]
    for t in roots:
        if t not in (q1, q2):
            a.append([t**k*T[c, t] % p for k in (0, 1, 2)] + [-1, 0, -t])
    for t in (u, v):
        a.append([t**k*T[e, t] % p for k in (0, 1, 2)] + [0, -1, -t])
    return det(a)


n, prod, fall = [0, 0], [1, 1], [0, 0]
fallback_values = []
for q1, q2 in permutations(roots, 2):
    O = tuple(t for t in roots if t not in (q1, q2))
    for c, e in permutations(roots, 2):
        i = int(c not in O)
        for u, v in combinations((t for t in O if t != c), 2):
            a = (q1, q2, c, e, u, v)
            b = tuple((1-x) % p for x in a[:4]) + tuple(sorted(((1-u) % p, (1-v) % p)))
            assert a != b
            if a > b:
                continue
            d = value(a)
            if not d:
                d = value(b)
                fall[i] += 1
                fallback_values.append(d)
            assert d
            n[i] += 1
            prod[i] = prod[i]*d % p
assert (n, prod, fall, fallback_values) == ([120, 240], [3, 107], [2, 1], [65, 83, 104])
print(p, n, prod, fall, fallback_values)
