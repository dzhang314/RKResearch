#!/usr/bin/env python3
"""Exact rank and chronology gates for the strict SDIRK10 three-port lift."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import sys

packet = Path(__file__).resolve().parents[2] / "research/real-sdirk9-triple-port-altered-grade"
for name, digest in (
    ("root.json", "832c2356b08fb99a84faa1f16e7b5315356edafe88e4d00907822e17ab7864ab"),
    ("triple.py", "2ad5cb72ee9aca14657cee10e8bf0ec84e0f70bd1b67ae2a6efbaaf06817d2bc"),
    ("witness.py", "922487905a85582dd2a836e9167f1d68bd8368a9d2bd0737185a31f22e458ac0"),
    ("family.py", "aade3e47b3060381d37b26acdc4e498d7db1634306510088d78aabdc7abd64f6"),
):
    assert sha256((packet / name).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(packet))
import family
import triple
import witness
assert all(Path(m.__file__).resolve().parent == packet for m in (family, triple, witness))
from witness import Ball, hull, integ, peval, prod, replay_root, shift

one = Ball.fromval(1)

def det(rows):
    n = len(rows)
    return sum((-1)**sum(p[i] > p[j] for j in range(n) for i in range(j))
               * prod(rows[i][p[i]] for i in range(n))
               for p in permutations(range(n)))

def enclose(x, digits=9):
    k = 10**digits
    return x.lo * k // Ball.unit, -(-x.hi * k // Ball.unit)

def inside(x, lo, hi, digits=0):
    k = 10**digits
    assert lo * Ball.unit < x.lo * k <= x.hi * k < hi * Ball.unit

def decimal_interval(lo, hi, digits):
    k = 10**digits
    return Ball(lo * Ball.unit // k, -(-hi * Ball.unit // k))

def main():
    triple.setup()
    _, v, w, z, G, R, _ = replay_root(packet / "root.json")
    P = hull([1-G*y for y in (v, w, z)])
    m = [integ(P, j) for j in range(7)]
    columns = [[m[j], m[j+1], m[j+2], m[j+1]/(j+1), m[j+2]/(j+1)]
               for j in range(5)]
    r = enclose(det(list(zip(*columns))), 24)
    assert r == (-15119180, -15119179)
    print("five-row moment determinant in units 1e-24:", r)

    a = R/G
    inside(a, 4623754351210, 4623754351211, 12)
    g2 = 2*a-1-a*a/2
    den = a**3-7*a*a+10*a-2
    inside(g2, -3, -2)
    inside(den, -7, -6)
    def K(b, j):
        return [one*0]*j + [b, -b-1, one]
    def mu(y, b, j):
        return shift(K(b, j), y)

    def test(y, j):
        return shift([one*0]*j + [-one, one], y)

    assert not det([[test(y, j) for j in range(2)] for y in (one, a)]).contains0()
    for b, t, bounds in (
        (2*a-1, -2*(a-1)*(3*a-5)/den, (-1076, -1075)),
        (4-a, 0, (98, 99)),
    ):
        g3 = 2*b-1-b*b/2+t*(a-1)
        assert not g3.contains0()
        r = det([[test(y, j) for j in range(3)] for y in (one, a)] +
                [[g3*a**j-g2*b**j for j in range(3)]])
        inside(r, *bounds)
        print("rank-two first-two-live determinant:", enclose(r))

    def H(b):
        return b*b-4*b+2-2*(b-1)/(a-3)

    for lo, hi, sign, d3_range, u1_range, det_range in (
        (715595435, 715595436, 1, (-880,-879), (-1528,-1527), (392,393)),
        (4516117969, 4516117970, -1, (5386,5387), (-2080,-2079), (10747,10748)),
    ):
        assert (sign*H(decimal_interval(lo, lo, 9))).lo > 0
        assert (sign*H(decimal_interval(hi, hi, 9))).hi < 0
        b = decimal_interval(lo, hi, 9)
        assert all(not (b-x).contains0() for x in (one, a))
        t = (b-1)/((a-1)*(a-3))
        d3 = b*b+b-1+t*(a*a-1)-b**3/3
        r = (2*g2*(1-b)-a*(a-b))/(2*g2*(1-b)-(a-b))
        u1 = 2*one/3-(b+r)/2
        inside(d3, *d3_range, 3)
        inside(u1, *u1_range, 3)
        B = [(a-b)*d3*mu(one, b, j)+(1-a)*u1*peval(
             [one*0]+[coef/(i+1) for i, coef in enumerate(K(b, j))], b)
             for j in range(2)]
        gate = det([[mu(a, b, j) for j in range(2)], B])
        inside(gate, *det_range, 3)
        print("exceptional root bracket and determinant:", (lo, hi), enclose(gate))

if __name__ == "__main__":
    main()
