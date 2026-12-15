"""Exact grouped SDIRK10 first-live-1 exclusion. Run with Python + SymPy."""
from itertools import product
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

# Reuse the existing sealed-packet hashes, directed dyadic arithmetic and
# first-two-row elimination, without copying the witness or its polynomials.
base = Path(__file__).resolve().parent
head = run_path(str(base / "sdirk16-triple-port.py"))
head["main"]()
from witness import Ball, dot, hull, integ, peval, pmul, replay_root, shift

_, v, w, h, G, _, _ = replay_root(head["packet"] / "root.json")
P = hull([1 - G*x for x in (v, w, h)])
m = [integ(P, j)/G**j for j in range(7)]  # integral of P(Y)*(Y/G)^j
data = run_path(str(base / "sdirk16-live-chronology.py"))
one, zero = Ball.fromval(1), Ball.fromval(0)
det = head["det"]


def roots(name, count):
    intervals = s.Poly(data[name]).intervals(eps=s.Rational(1, 2**180))
    assert len(intervals) == count and all(k == 1 for _, k in intervals)
    return [Ball(int(s.floor(lo*Ball.unit)), int(s.ceiling(hi*Ball.unit)))
            for (lo, hi), _ in intervals]


def quadratic(f):
    # Coefficients of a degree-at-most-two polynomial, constant term first.
    t, u, v = f(zero), f(one), f(-one)
    return [t, (u-v)/2, (u+v)/2-t]


def cert(x, tag):
    assert not x.contains0(), (tag, x)
    gap = min(abs(x.lo), abs(x.hi))
    minima[tag] = min(minima.get(tag, 0), gap.bit_length()-1-Ball.bits)


# On polynomials of degree <=4: D[r] tests the primitive defect against X^r.
D = [[m[j+r+1]/(j+1)-m[j+r] for j in range(5)] for r in (0, 1)]


def penult(K):
    return [dot(D[1], K), -dot(D[0], K)]


def gate(t, tail):
    first = [[m[j+r+1]-t*m[j+r] for j in range(5)] for r in (0, 1)]
    return det(first+D+[tail])


def sylvester(F, Q):
    return det([F+[zero], [zero]+F, Q+[zero], [zero]+Q])


def regular(a, b, z, K):
    W1, Wz = -shift(K, one), -shift(K, z)
    cert(W1, "W1")
    tail = [W1*z**j-Wz for j in range(5)]

    F = quadratic(lambda t: gate(t, tail))
    cert(peval(F, a), "last a")
    cert(peval(F, b), "last b")

    # The last clock is now fresh. If the penultimate is also fresh,
    # its necessary equation is linear in t.
    L = hull([one, z, a, b])
    C = penult(L)
    cert(det([F, C+[zero], [zero]+C]), "penult free")

    # Otherwise eliminate the last remaining unknown label u using V=uU.
    U = [dot(m[1:], L), -dot(m, L)]
    V = [dot(m[2:], L), -dot(m[1:], L)]
    for other, label in ((b, "a"), (a, "b")):
        L0 = hull([one, z, other])
        A, B = penult([zero]+L0), penult(L0)
        Q = [x-y for x, y in zip(pmul(U, A), pmul(V, B))]
        cert(sylvester(F, Q), "penult "+label)


minima = {}
for a, z in product(roots("quadratic", 2), roots("sextic", 6)):
    b = 2*a-1
    t = -2*(a-1)*(3*a-5)/(a**3-7*a**2+10*a-2)
    g2 = 2*a-1-a*a/2
    g3 = 2*b-1-b*b/2+t*(a-1)
    K = pmul([-one, one], [a*g3-b*g2, g2-g3])
    regular(a, b, z, K)
assert min(minima.values()) >= -33
print("regular: excluded 2 x 6 root pairs; base-2 lower exponents:", minima)


def exceptional(a, b, z):
    H = hull([one, b])
    K = pmul(H, [-shift([zero]+H, b), shift(H, b)])
    W1, Wz = -shift(K, one), -shift(K, z)
    cert(W1, "W1")
    t = (b-1)/((a-1)*(a-3))
    d3 = b*b+b-1+t*(a*a-1)-b**3/3
    r = (b**3-6*b*b+12*b-4)/(b*b)
    u1 = 2*one/3-(b+r)/2
    cert(d3, "d3")
    cert(u1, "u1")
    cert(one-b, "1-b")
    cert(z-b, "z-b")

    # T!=b: R(b)=0, in addition to ordinary tail equation.
    tail = [W1*z**j-Wz for j in range(5)]
    e = [b**j for j in range(5)]
    F = quadratic(lambda t: gate(t, tail))
    J = quadratic(lambda t: gate(t, e))
    cert(sylvester(F, J), "last not b")

    # T=b: the coefficients are d3 times the ordinary tail plus
    # (Wz*u1-W1*uz)e. Eliminate uz via (X-b)u proportional to W.
    tail2 = [d3*(z-b)*c+Wz*u1*(z-one)*q for c,q in zip(tail,e)]
    cert(gate(b, tail2), "last b")

minima = {}
for b, z in product(roots("P", 6), roots("Z", 6)):
    a = 3+2*(b-1)/(b*b-4*b+2)
    exceptional(a, b, z)
assert min(minima.values()) >= -64
print("exceptional: excluded 6 x 6 root pairs; base-2 lower exponents:", minima)
