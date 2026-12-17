"""Actual nonzero-total U0 dirty11 gates; exact arithmetic at the pinned split place."""
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
import sys

import sympy as sp


provider = Path(sys.argv[1])
assert sha256(provider.read_bytes()).hexdigest() == (
    "832425a11a8cb6bb774bb10024c710ef0f76bdbaeb8e6fed7831b2841028963d"
)
bank = run_path(str(provider))
p, nodes, D5 = (bank[name] for name in ("p", "roots", "D5"))
ev, integral = (bank[name] for name in ("ev", "integral"))
assert p == 113
X = sp.Symbol("X")


def pol(expr):
    return sp.Poly(expr, X, modulus=p)


def inv(value):
    return pow(int(value) % p, -1, p)


F0 = pol(X * sum(c * X**i for i, c in enumerate(D5)))
lam = {y: ev(integral([0, *D5]), 1-y) for y in nodes}
assert list(lam.values()) == [75, 60, 104, 50, 82]
beta = {y: inv(lam[y] * prod(y-z for z in nodes if z != y)) for y in nodes}


def scalar(a, e, nodes_to_sum, weights, G, B):
    E = pol(prod(X-r for r in nodes_to_sum))
    ans = E * (weights[a] * (a*a-e) * inv(a) * G.eval(1-a))
    for r in nodes_to_sum:
        ans += (
            pol(a-X) * E.exquo(pol(r-X)) *
            (weights[r] * (r-e) * B.eval(1-r))
        )
    return ans


def seen(k, E, H, den):
    assert E.degree() == H.degree() == (4-k)
    assert sp.gcd(E, H).degree() == 0
    values = [int(sp.resultant(E, H)), int(E.LC()), int(H.LC()), den]
    counts[k] += 1
    products[k] = [a*b % p for a, b in zip(products[k], values)]


counts, products = [0, 0], [[1]*4, [1]*4]
living_n, living_product = 0, 1
for a, c, d, u, t in permutations(nodes):
    if u > t:
        continue
    den = (a-u)*(a-t)+u*t
    q = a*u*t*inv(den) % p
    gamma = (4-2*a*q*inv(u*t)) % p
    G = F0.exquo(pol(X-(1-a)))
    B = pol(X) * G.diff() - 5*G
    W = {
        y: beta[y] * y**3 * (2*y*y-6*a*y+5*a*a) * inv(240) % p
        for y in nodes
    }
    if c < d:
        E = scalar(a, q, (c, d, u, t), W, G, B)
        H = pol(
            3*(2*X-a)*(X-c)*(X-d)*(X-q) +
            X*(X-a)*((c+d-2*X)*(X-q)-gamma*(X-c)*(X-d))
        )
        seen(0, E, H, den)

    E = scalar(a, d, (c, u, t), W, G, B)
    H = pol(
        3*(2*X-a)*(X-c)*(X-q) +
        X*(X-a)*(c+q-2*X-gamma*(X-c))
    )
    seen(1, E, H, den)

    # Retain the actual H5(d) term, then clear its coefficient and
    # both fractions in the living V12/U12. No inverse of W[d] is used.
    tail = sum(W[r] * B.eval(1-r) for r in (c, u, t))
    Tnum = -W[a]*G.eval(1-a)*(a*a-d)-a*(a-d)*tail
    Tden = a*(a-d)*W[d]
    bnum = -2*Tnum*(d-q)
    bden = 21*lam[d]*Tden
    rnum = bnum*(d-a*inv(2))+gamma*bden
    rden = bnum*d*(d-a)*inv(4)+(d-q)*bden
    pair = (d-c)*(d-q)
    value = ((3*(2*d-a)*pair+d*(d-a)*(c+q-2*d))*rden -
             d*(d-a)*pair*rnum) % p
    assert value
    living_product = living_product*value % p
    living_n += 1

assert counts == [30, 60] and products == [[55, 103, 36, 69], [78, 1, 53, 15]]
assert (living_n, living_product) == (60, 30)
print(p, counts, products, living_n, living_product)
