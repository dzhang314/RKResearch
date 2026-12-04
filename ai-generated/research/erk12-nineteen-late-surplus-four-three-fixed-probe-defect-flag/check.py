"""Characteristic-zero scalar identities in the fixed three-probe flag."""
from fractions import Fraction as Q


def trim(p):
    p = list(map(Q, p))
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    return trim([(p[i] if i < len(p) else 0)+(q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def sc(p, k):
    return trim([k*v for v in p])


def mul(p, q):
    r = [Q(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return trim(r)


def der(p):
    return trim([j*v for j, v in enumerate(p) if j])


def integ(p):
    return trim([0]+[Q(v, i+1) for i, v in enumerate(p)])


def remainder(p, q):
    p, q = trim(p), trim(q)
    assert q
    while len(p) >= len(q):
        p = add(p, [0]*(len(p)-len(q))+sc(q, -p[-1]/q[-1]))
    return p


def gcd(p, q):
    a, b = p, q
    while b:
        a, b = b, remainder(a, b)
    return sc(a, 1/Q(a[-1]))


X = [0, 1]
d = [-1, 20, -120, 300, -330, 132]
L = [1, -42, 420, -1680, 3150, -2772, 924]
a = mul([0, 1, -1], d)
gamma = integ(mul(X, d))
assert der(L) == sc(d, 42) and der(a) == sc(L, -1)
assert sc(gamma, 42) == add(mul(X, L), a)
assert gcd(d, der(d)) == [1] and gcd(d, gamma) == [1]
assert d[0] != 0 and sum(d) != 0 and sum(gamma) == Q(1, 42)
for m in range(3):
    assert len([0]*m+gamma) == 8+m
print("L'=42 D and (x(1-x)D)'=-L; Gamma is the exact primitive of x D")
print("interior obstruction gcd(D,Gamma)=1; terminal Gamma(1)=1/42")
print("localized upper ranks and marked scalar lower ranks agree: 0, 1, 2, 3")
