#!/usr/bin/env python3
"""Independent fixed h/k cross-product check; no role or root search."""
import json
from fractions import Fraction as F
from math import prod

MOD = 643
ROLE = (69, 101)
REST = (265, 322, 379, 543, 575)
CASES = (
    ("h", F(2, 3), F(-3, 2), (46, 181, 416, 450, 473, 218, 364, 10)),
    ("k", F(3, 5), F(15, 14), (170, 278, 294, 338, 302, 331, 639, 54)),
)


def reduce(q):
    q = F(q)
    if not q.denominator % MOD:
        raise ArithmeticError("nonunit rational denominator")
    return q.numerator * pow(q.denominator, -1, MOD) % MOD


def unit(q):
    if not reduce(q):
        raise ArithmeticError("nonunit original divisor")
    return q


def run(tag, w, z):
    g, h, k, j = 5 - 7*w, 2 - 3*w, 5*w - 3, 1 - 2*w
    s, D = g*z, 21*k
    P = 3*(1-w)-2*j*z
    if tag == "h":
        b = g*(3-14*h*z)/unit(D)
        p = 6 - s*s/unit(b)
    else:
        p = P/unit(h)
        b = s*s/unit(6-p)
    y = s/unit(p)
    theta = p/unit(2*p-3)
    R = (1-w)/unit(1-3*w+2*y)

    def S(x):
        return x**4/4 - s*x**3/3 + b*x**2/2

    q = w*(w*w-s*w+b)*(w-y)
    Fw = S(w) + R*q
    rho = w + (3*theta+2)*Fw/unit((1-w)**2*w*(F(1,4)+R))
    ratio = (y-rho)*S(y)/unit((w-rho)*Fw)
    W, Y = (reduce(ROLE[0]*u) for u in (w, y))
    PW, PY = (prod(v-u for u in REST) % MOD for v in (W,Y))
    num, den = ratio.numerator % MOD, ratio.denominator % MOD
    return W,Y,PW,PY,num,den,PY*den%MOD,PW*num%MOD


def main():
    rows = []
    for tag,w,z,expected in CASES:
        row = run(tag,w,z)
        if row != expected or row[-2] == row[-1]:
            raise ArithmeticError("unexpected fixed residue " + tag)
        rows.append([tag,row])
    print(json.dumps({"prime":MOD,"role":ROLE,"crossed_products":rows},
                     separators=(",",":")))


if __name__ == "__main__":
    main()
