"""Exclude the (9,10) neutral nonfixed-host chronology.

Exact F_283 stationary-cubic arithmetic. No nonunit division is used, and
the entire cubic quotient is tested, not selected host residues.
"""
from itertools import combinations
from functools import reduce

p = 283

def mod(x):
    return x % p

def trim(a):
    a = [x % p for x in a]
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a

def add(a, b):
    return trim([(a[i] if i < len(a) else 0)
                 + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])

def scale(a, c):
    return trim([x*c for x in a])

def sub(a, b):
    return add(a, scale(b, -1))

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return trim(c)

def divide(a, b):
    a = trim(a)
    q = [0]*max(1, len(a)-len(b)+1)
    while any(a) and len(a) >= len(b):
        k = (a[-1]*pow(b[-1], -1, p)) % p
        d = len(a)-len(b)
        q[d] = k
        a = sub(a, [0]*d+scale(b, k))
    return trim(q), a

def ev(a, x):
    return reduce(lambda v, y: (v*x+y) % p, a[::-1], 0)

def hull(roots):
    return reduce(lambda f, x: mul(f, [-x, 1]), roots, [1])

def J(a, x):
    return sum(v*pow(i+1, -1, p)*pow(x, i+1, p)
               for i, v in enumerate(a)) % p

def det3(A):
    a, b, c = A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0])) % p

R = tuple(y for y in range(p)
          if ev([-1, 20, -120, 300, -330, 132], 1-y) == 0)
assert R == (69, 106, 142, 178, 215) and 0 not in R and 1 not in R
assert 132 % p and 5 % p
guard_product = leading_product = 1
count = unit_leaders = divisions = 0
for roots in combinations(R, 3):
    others = [(1-x) % p for x in R if x not in roots]
    P = hull([(1-x) % p for x in roots])
    H = hull(roots)
    G = trim([(i+2)*x for i, x in enumerate(H)])

    # Quotient coefficients are ordinary short lists in reflected host p.
    def red(a):
        return divide(a, G)[1]

    Z, O = [0], [1]
    K = red([1, -1])

    def ea(a, b):
        return red(add(a, b))

    def es(a, b):
        return red(sub(a, b))

    def ec(a, c):
        return red(scale(a, c))

    def em(a, b):
        return red(mul(a, b))

    def kp(n):
        return reduce(em, [K]*n, O)

    pk = reduce(lambda v, x: ea(em(v, K), [x]), P[::-1], Z)

    def norm(a):
        cols = [red([0]*j+a) for j in range(3)]
        cols = [c+[0]*(3-len(c)) for c in cols]
        return det3(list(zip(*cols)))

    def ei(a):
        global pivots
        assert norm(a), ('nonunit pivot', roots, a)
        pivots += 1
        r, s, t, u = G, a, Z, O
        while any(s):
            q, rr = divide(r, s)
            r, s, t, u = s, rr, u, sub(t, mul(q, u))
        assert len(r) == 1 and r[0]
        v = red(scale(t, pow(r[0], -1, p)))
        assert em(v, a) == O
        return v

    # Polynomial in the unknown forward clock s over the coefficient ring.
    def st(a):
        while len(a) > 1 and not any(a[-1]):
            a.pop()
        return a

    def sa(a, b):
        return st([ea(a[i] if i < len(a) else Z,
                      b[i] if i < len(b) else Z)
                   for i in range(max(len(a), len(b)))])

    def ss(a, c):
        return st([em(x, c) for x in a])

    def su(a, b):
        return sa(a, ss(b, [-1]))

    def sm(a, b):
        c = [Z]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] = ea(c[i+j], em(x, y))
        return st(c)

    def sd(a, b):
        a = st(list(a))
        c = ei(b[-1])
        q = [Z]*max(1, len(a)-len(b)+1)
        while any(any(x) for x in a) and len(a) >= len(b):
            d = len(a)-len(b)
            k = em(a[-1], c)
            q[d] = k
            a = su(a, [Z]*d+ss(b, k))
        return st(q), a

    def sg(a, b):
        while any(any(x) for x in b):
            a, b = b, sd(a, b)[1]
        return ss(a, ei(a[-1]))

    def det(A):
        a, b, c = A
        return sa(su(sm(a[0], su(sm(b[1], c[2]), sm(b[2], c[1]))),
                     sm(a[1], su(sm(b[0], c[2]), sm(b[2], c[0])))),
                  sm(a[2], su(sm(b[0], c[1]), sm(b[1], c[0]))))

    for a, b in (others, others[::-1]):
        pivots = 0
        ai = [J([0]*j+P, a) for j in range(3)]
        bi = [J([0]*j+P, b) for j in range(3)]
        da = (ai[2]-a*ai[1]) % p
        pa = ev(P, a)
        p0 = P[0]
        for f in (a, pa, p0, ai[1], da):
            assert f, ('zero fixed denominator', roots, a, b)
            guard_product = guard_product*f % p
        k = ((ai[2]*bi[1]-ai[1]*bi[2])
             *pow(pa*a*da % p, -1, p)) % p
        g = [(v-k*pa*pow(a, j, p)) % p for j, v in enumerate(bi)]
        r = g[1]*pow(ai[1], -1, p) % p
        c0 = (g[0]-r*ai[0])*pow(p0, -1, p) % p
        assert (g[2]-r*ai[2]) % p == 0

        def moment(x, n):
            return pow(x, n+1, p)*pow(n+1, -1, p) % p

        # Four exact rows of (3), on the monomial X**n, with tau=2s.
        def L(i, n):
            ma, ya = moment(a, n), moment(a, n+1)
            mb, yb = moment(b, n), moment(b, n+1)
            if i == 0:
                return st([es(ec(em(pk, K), ya), ec(kp(n), ai[2])),
                           ea(ec(pk, -2*ya), ec(kp(n), 2*ai[1]))])
            if i == 1:
                return st([es(ec(K, ai[1]), [ai[2]]) if n == 0 else Z,
                           es(ec(es(ec(K, ma), [ya]), 2*p0),
                              es(ec(K, 2*ai[0]), [2*ai[1]])
                              if n == 0 else Z)])
            if i == 2:
                return [[(yb-r*ya-k*pow(a, n+1, p)) % p]]
            assert i == 3
            return [[(mb-r*ma-k*pow(a, n, p)
                      -(c0 if n == 0 else 0)) % p]]

        E = [[sa(su(L(i,j+2), sm([Z,[3]],L(i,j+1))),
                 sm([Z,Z,[2]],L(i,j)))
              for j in range(3)] for i in range(4)]
        qs = []
        for rows in combinations(range(4), 3):
            q, rr = sd(det([E[i] for i in rows]), [[v] for v in P])
            assert not any(any(x) for x in rr)
            qs.append(q)
            n = norm(q[-1])
            assert n
            leading_product = leading_product*n % p
            unit_leaders += 1
        assert [len(q)-1 for q in qs] == [5,5,4,4]
        assert reduce(sg, qs) == [O], ('nonunit gcd', roots, a, b)
        assert pivots == 17
        divisions += pivots
        count += 1

assert (count,guard_product,unit_leaders,leading_product,divisions) == (
    20,238,80,108,340)
print('mod283 proper roots:', R)
print('20 cases; 100 fixed guards product 238; 80 leading units product 108')
print('340 checked unit inverses; all saturated degrees 5,5,4,4; all gcds 1')
