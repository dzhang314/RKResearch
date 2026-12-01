#!/usr/bin/env python3
"""Exact orientation tests for the independent early raw outflow exit."""

from itertools import permutations
from math import prod

MOD = 479
ROOTS = (64, 163, 240, 317, 416)
D = (-1, 20, -120, 300, -330, 132)
K = (0, 1, -21, 140, -420, 630, -462, 132)
WD = tuple(i*c for i,c in enumerate(K) if i)
WU = (10, -1638, 21378, -94920, 186060, -166320, 55440)


def evaluate(cs, x):
    return sum(c*x**j for j,c in enumerate(cs))


def integral60(cs, x, mark):
    assert all(60 % (j+mark+1) == 0 for j in range(len(cs)))
    return sum(c*(60//(j+mark+1))*x**(j+mark+1) for j,c in enumerate(cs))


def determinant(m):
    (a,b,c),(d,e,f),(g,h,i) = m
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def row(theta, xi):
    r,s,t = [x for x in ROOTS if x not in (theta,xi)]
    P = (-r*s*t,r*s+r*t+s*t,-r-s-t,1)
    a,b = 1-theta,1-xi
    dd = b**5*(2*a-b)
    nd = -a**4*(2*a*a-6*a*b+5*b*b)
    sd,sn = evaluate(WU,theta)*evaluate(WD,xi),evaluate(WU,xi)*evaluate(WD,theta)
    u,v = sn*xi*evaluate(P,xi),sd*theta*evaluate(P,theta)
    dp,np = u*dd-v*nd,xi*u*dd-theta*v*nd
    da = 60*theta*(theta*dp-np)*evaluate(P,theta)
    na = integral60(P,xi,2)*dp-np*integral60(P,xi,1)
    ga,gb,gc = sd*dd*da,sd*nd*da,60*sn*dd*na
    mat = []
    for f in ((0,1),(0,-b,1),(0,0,-b,1)):
        z = evaluate(f,b)
        mat.append((
            ga*integral60(f,a,0)+gb*integral60(f,b,0)-gc*z,
            ga*integral60(f,a,1)+gb*integral60(f,b,1)-gc*b*z,
            integral60(f,b,0),
        ))
    return tuple(x % MOD for x in (dd,sd,dp,da,na,determinant(mat)))


def main():
    assert 60*420*132 % MOD and len(set(ROOTS)) == 5
    assert all(evaluate(D,x) % MOD == 0 for x in ROOTS)
    weights = [0]*7
    for j in range(7):
        assert 420 % (j+1) == 0
        for m in range(j+1,8):
            weights[m-1-j] += K[m]*(420//(j+1))
    assert tuple(weights) == WU
    rows = [row(theta,xi) for theta,xi in permutations(ROOTS,2)]
    assert len(rows) == 20 and all(all(r) for r in rows)
    products = tuple(prod(r[j] for r in rows) % MOD for j in range(6))
    assert products == (350,445,122,144,211,265)
    print("EXACT: 20 early outflow orientations, products 350/445/122/144/211/265 mod 479")


if __name__ == "__main__":
    main()
