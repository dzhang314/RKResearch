"""Exact fixed-clock tests for the two late overlap cases."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
A = module_from_spec(spec)
spec.loader.exec_module(A)
A.SPLITS.update({1013: (347,468,507,546,667),
                 1549: (238,392,775,1158,1312)})


def check(prime, equal_expected, other_expected=None):
    roots, cards, f, _ = A.fixed(prime)
    omega = {a: A.ev(A.J(cards[a]), 1) for a in roots}
    Fp = A.derivative(A.F)
    equal, other = [], []
    for x, y in permutations(roots, 2):
        tail = [a for a in roots if a not in (x,y)]
        sites = [y, *tail]
        gx = A.derivative(A.divlin(A.D,x))

        def true_advance(r):
            j1 = A.J(cards[r])
            u = {a: A.unit(A.ev(j1,a)-f[a]*A.ev(j1,x)/f[x], prime) for a in sites}
            return j1, u, prod(A.md(t,prime) for t in u.values()) % prime

        _, u1, scale = true_advance(y)
        bb = {a: A.unit(Q(a*A.ev(Fp,a), y*A.ev(Fp,y)*(a-y)), prime) for a in tail}
        m = [[1,a,u1[a]/((a-x)*bb[a])] for a in tail]
        det = A.det(m,prime)
        assert scale and det
        equal.append((scale,det))

        if other_expected is None:
            continue
        for z,c,d in permutations(tail):
            yc,yd = 1-c,1-d
            gc = omega[c]*yc*yc*(Q(yc,yd)-Q(3,2))
            gd = -omega[d]*yd*yd/2
            for r in tail:
                j1,u1,scale = true_advance(r)
                j2 = A.J(j1)
                s1 = {a:A.unit(A.ev(gx,a)*u1[a],prime) for a in tail}
                i = lambda a: ((a-y)*A.ev(j2,x)/f[x]+(x-a)*A.ev(j2,y)/f[y])/(x-y)
                u2 = {a:A.ev(j2,a)-f[a]*i(a) for a in tail}
                gz = ((z-d)*gc*s1[c]+(c-z)*gd*s1[d])/((c-d)*s1[z])
                val = A.md(gz*u2[z]+gc*u2[c]+gd*u2[d],prime)
                assert val
                other.append((scale,val))

    got = tuple(prod(x)%prime for x in zip(*equal))
    assert len(equal)==20 and got==equal_expected
    print(f"20 actual same-clock second-honest determinants: {got} mod {prime}")
    if other_expected is not None:
        got = tuple(prod(x)%prime for x in zip(*other))
        assert len(other)==360 and got==other_expected
        print(f"360 actual later-honest overlap gates: {got} mod {prime}")


if __name__ == "__main__":
    for args in ((181,(34,4)),(479,(213,146),(97,12)),
                 (1013,(779,886),(208,118)),(1549,(1145,679),(1260,267))):
        check(*args)
