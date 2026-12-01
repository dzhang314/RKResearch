#!/usr/bin/env python3
"""Exact delayed width-19 outflow gates at the five fixed real nodes."""

from itertools import permutations
from math import prod

MOD = 479
R = (64, 163, 240, 317, 416)
D = (-1, 20, -120, 300, -330, 132)
K = (0, 1, -21, 140, -420, 630, -462, 132)
WD = tuple(i*a for i, a in enumerate(K) if i)
WU = (10, -1638, 21378, -94920, 186060, -166320, 55440)


def val(p, x):
    return sum(a*x**i for i,a in enumerate(p))


def main():
    assert 132*60*420 % MOD and len(set(R)) == 5
    assert all(val(D,x) % MOD == 0 for x in R)
    w = [0]*7
    for j in range(7):
        assert 420 % (j+1) == 0
        for m in range(j+1,8):
            w[m-1-j] += K[m]*(420//(j+1))
    assert tuple(w) == WU
    assert prod(val(WU,x) for x in R) % MOD == 116
    assert prod(val(WD,x) for x in R) % MOD == 317
    rows = []
    for theta, xi in permutations(R,2):
        r1,r2,r3 = [x for x in R if x not in (theta,xi)]
        s1,s2,s3 = r1+r2+r3,r1*r2+r1*r3+r2*r3,r1*r2*r3
        P = (-s3,s2,-s1,1)
        dstar = sum(c*(60//(j+2))*xi**(j+2) for j,c in enumerate(P))
        nstar = sum(c*(60//(j+3))*xi**(j+3) for j,c in enumerate(P))
        assert dstar % MOD and (nstar-xi*dstar) % MOD
        u = xi*(xi*dstar-nstar)*val(P,xi)*val(WU,xi)*val(WD,theta)
        d = theta*(theta*dstar-nstar)*val(P,theta)*val(WU,theta)*val(WD,xi)
        a,b = 1-theta,1-xi
        gate = -d*a**5*(a-2*b) + u*b**4*(5*a*a-6*a*b+2*b*b)
        rows.append((d % MOD, gate % MOD))
    assert len(rows) == 20 and all(d and g for d,g in rows)
    assert prod(d for d,g in rows) % MOD == 210
    assert prod(g for d,g in rows) % MOD == 307
    print("EXACT: 20 delayed outflow orientations, denominator 210 and gate 307 mod 479")


if __name__ == "__main__":
    main()
