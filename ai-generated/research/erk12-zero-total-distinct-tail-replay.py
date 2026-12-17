from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

path = Path(sys.argv[1])
src = path.read_bytes()
assert sha256(src).hexdigest() == "d90c77f919409f2cc2fb6af1e7387b3dc048c48ac841654435cdd1e9fd43926d"
old = {"__name__": "__main__", "__file__": str(path)}
exec(compile(src, str(path), "exec"), old)
p, roots, inv, prod = [old[k] for k in ("p", "roots", "inv", "prod")]


def rval(a, u, t, y):
    return y*(a-u)*(a-t)+(y-a)*u*t


def forms(a, c, d, modulus=p, grid=roots):
    u, t = (y for y in grid if y not in (a, c, d))
    inverse = lambda z: pow(int(z) % modulus, -1, modulus)

    def R(y):
        return rval(a, u, t, y) % modulus

    def F(y):
        return (y-c)*(y-d)*(y-u)*(y-t) % modulus

    def M(y):
        return y*y*(6*y*y-15*a*y+10*a*a) % modulus  # 120 times true M

    scale = 4*R(a)*M(a)*inverse(a*F(a)) % modulus

    def J(y):
        return 120*(y-c)*(y-d)*(y-a)*R(y) % modulus

    def G(y):
        return (-4*R(y)*M(y)*inverse(y)+scale*F(y)) % modulus

    return J, G, (u, t)


def cross(a, c, d, y):
    J, G, _ = forms(a, c, d)
    return (J(1)*G(y)-J(y)*G(1)) % p


# Original p239 transcript; the dirty entries are historical only.
dirty, clean, fallback = [[], []], [], []
for a in roots:
    other = [y for y in roots if y != a]
    for c, d in combinations(other, 2):
        J, G, late = forms(a, c, d)
        for x in (*late, 1):
            v = ((x-a)*J(x)-(c+d-2*x)*G(x)) % p
            dirty[int(x == 1)].append(v)
        for y in other:
            v = cross(a, c, d, y)
            if not v:
                b, e, f, z = ((1-x) % p for x in (a,c,d,y))
                e, f = sorted((e,f))
                v = cross(b,e,f,z)
                fallback.append(((a,c,d,y), v))
            clean.append(v)

receipt = [(len(v), prod(v)) for v in (*dirty, clean)]
assert receipt == [(60, 25), (30, 10), (120, 216)]
assert fallback == [((61, 120, 179, 99), 167)]
print(p, receipt, fallback)


# Corrected same-clock test: retain V12*A12,11 in the true UA read.
from math import prod as integer_product
q = 113
def D5(y):
    return (132*y**5-330*y**4+300*y**3-120*y**2+20*y-1) % q

grid = [y for y in range(q) if D5(y) == 0]
assert grid == [7, 21, 57, 93, 107]
assert D5(0)*D5(1) % q
assert all((660*y**4-1320*y**3+900*y**2-240*y+20) % q for y in grid)
fixed = [[], []]
for a in grid:
    for c, d in combinations([y for y in grid if y != a], 2):
        J, G, (u, t) = forms(a, c, d, q, grid)
        theta = 2*(a-2*u)*(a-2*t) % q
        assert theta
        for x in (u, t, 1):
            R = rval(a, u, t, x) % q
            assert R
            z = (R*((x-a)*J(x)-(c+d-2*x)*G(x))+(x-c)*(x-d)*theta*G(x)) % q
            assert z
            fixed[int(x == 1)].append(z)
corrected = [(len(xs), integer_product(xs) % q) for xs in fixed]
assert corrected == [(60, 44), (30, 48)]
print(q, corrected)
