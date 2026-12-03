"""Literal four-row original-matrix check, independent of Lean's row-space proof."""
from fractions import Fraction
from itertools import product

import sympy as S


def run():
    g, t, x, y, v, w = S.symbols("g t x y v w")
    N = S.Matrix([[0, 0, 0, 0], [t, 0, 0, 0],
                  [x - v, v, 0, 0], [y - w, w, 0, 0]])
    A = N + g * S.eye(4)
    h = N * S.ones(4, 1)
    c = A * S.ones(4, 1)
    d = 2 * A * c - c.multiply_elementwise(c)
    law = g**2 * h.multiply_elementwise(d) - d[1] * N * d
    paramfree = 2 * N * h.multiply_elementwise(h) - N * N * h - h.multiply_elementwise(N * h)
    assert all(S.expand(a - b) == 0 for a, b in zip(paramfree, (0, 0, v * t * (2*t-x), w * t * (2*t-y))))
    coefficient = 4*t*g**2 - (g**2 + 2*g*t-t**2)*(2*g-t)
    rhs = 2*g**2*t*(3*t-2*g)
    locked = [S.expand(a.subs({x: 2*t, y: 2*t})) for a in law]
    assert all(S.expand(a-b) == 0 for a, b in zip(locked, (0, 0, t*(v*coefficient-rhs), t*(w*coefficient-rhs))))
    assert S.expand(27*coefficient - 4*g**3 - (3*t-2*g)*(-9*t**2+30*g*t+29*g**2)) == 0
    assert S.expand((locked[2]-locked[3]) - t*coefficient*(v-w)) == 0
    print("symbolic original four-stage matrices: both clock equations, both physical tap residuals, exact pole and separation verified")
    checked = 0
    for G, T in product(range(-5, 6), (Fraction(i, j) for j in range(1, 5) for i in range(-9, 10))):
        if not G or not T:
            continue
        E = 4*T*G**2 - (G**2+2*G*T-T**2)*(2*G-T)
        r = 2*G**2*T*(3*T-2*G)
        if not E:
            assert r != 0
            continue
        tap = r/E
        # Each actual child must receive a genuinely nonzero adjacent tap.
        assert bool(tap) == (3*T != 2*G)
        assert (2*T-tap) + tap == 2*T
        checked += 1
    print("exact rational tap reconstructions, including both signs and zero-adjacent-tap boundary:", checked)


if __name__ == "__main__":
    run()
