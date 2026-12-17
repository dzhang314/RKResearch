from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
import sys

PIN = (
    "247bc36ef22f1605c618166b0874f3b69d1c66c4705f4162ae81c13ff01ff904",
    "832425a11a8cb6bb774bb10024c710ef0f76bdbaeb8e6fed7831b2841028963d",
    "9ac52811ddcbae7c70ae1ea83a25f3885a837e9ff46d6392c0ef3b620446bd0f",
    "d90c77f919409f2cc2fb6af1e7387b3dc048c48ac841654435cdd1e9fd43926d",
)
paths = [Path(arg) for arg in sys.argv[1:]]
assert len(paths) == len(PIN)
sources = [path.read_bytes() for path in paths]
assert tuple(sha256(src).hexdigest() for src in sources) == PIN


def provider(i):
    argv = sys.argv[:]
    sys.argv = [str(paths[i]), str(paths[i + 1])]
    old = {"__name__": "__main__", "__file__": str(paths[i])}
    try:
        exec(compile(sources[i], str(paths[i]), "exec"), old)
    finally:
        sys.argv = argv
    return old


repeat, distinct = provider(0), provider(2)


def split(p, expected):
    d5 = lambda y: (132*y**5-330*y**4+300*y**3-120*y**2+20*y-1) % p
    d5der = lambda y: (660*y**4-1320*y**3+900*y**2-240*y+20) % p
    roots = [y for y in range(p) if d5(y) == 0]
    assert roots == expected and all(d5der(y)*y*(y-1) % p for y in roots)
    return roots


p = 239
roots = split(p, [61,99,120,141,179])
repeat["p"] = p
values = []
for a,c,u,t in permutations(roots, 4):
    Q, f, g = repeat["densities"](a, c)
    l1, l2 = (repeat["al"](a, c, Q, h) for h in (f, g))
    ev = repeat["ev"]
    B = lambda h,l,r: (ev(h,r)-l(r)*ev(Q,r)) % p
    z = (B(f,l1,u)*B(g,l2,t)-B(f,l1,t)*B(g,l2,u)) % p
    assert z
    values.append(z)
assert (len(values), prod(values) % p) == (120,120)
print("proper-critical repeat",p,len(values),prod(values)%p)

p = 283
roots = split(p, [69,106,142,178,215])
values = [[],[]]
inv = lambda a: pow(a % p, -1, p)
for a,c,u,t in permutations(roots, 4):
    d = a*u*t*inv((a-u)*(a-t)+u*t) % p
    J,G,_ = distinct["forms"](a,c,d,p,(a,c,d,u,t))
    for e in (c,u,t):
        b = (1+e)*inv(2) % p
        cross = lambda x,y: (J(x)*G(y)-J(y)*G(x)) % p
        z = cross(1,b)
        assert z
        values[0].append(z)
        for r in (c,u,t):
            if r == e:
                continue
            for x in (1,b):
                z = cross(x,r)
                assert z
                values[1].append(z)
counts = [len(v) for v in values]
products = [prod(v) % p for v in values]
assert (counts,products) == ([360,1440],[100,116])
print("proper-critical distinct",p,counts,products)
