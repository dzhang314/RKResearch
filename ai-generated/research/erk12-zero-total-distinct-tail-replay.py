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


def forms(a, c, d):
    u, t = (y for y in roots if y not in (a, c, d))

    def R(y):
        return (y*(a-u)*(a-t)+(y-a)*u*t) % p

    def F(y):
        return (y-c)*(y-d)*(y-u)*(y-t) % p

    def M(y):
        return y*y*(6*y*y-15*a*y+10*a*a) % p  # 120 times true M

    scale = 4*R(a)*M(a)*inv(a*F(a)) % p

    def J(y):
        return 120*(y-c)*(y-d)*(y-a)*R(y) % p

    def G(y):
        return (-4*R(y)*M(y)*inv(y)+scale*F(y)) % p

    return J, G, (u, t)


def cross(a, c, d, y):
    J, G, _ = forms(a, c, d)
    return (J(1)*G(y)-J(y)*G(1)) % p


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
