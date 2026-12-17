from hashlib import sha256
from itertools import permutations
from pathlib import Path
import sys

path = Path(sys.argv[1])
source = path.read_bytes()
assert sha256(source).hexdigest() == "832425a11a8cb6bb774bb10024c710ef0f76bdbaeb8e6fed7831b2841028963d"
old = {"__name__": "__main__", "__file__": str(path)}
exec(compile(source, str(path), "exec"), old)
p, roots = old["p"], old["roots"]


def inv(x):
    return pow(x % p, -1, p)


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return c


def ev(a, y):
    v = 0
    for x in reversed(a):
        v = (v*y+x) % p
    return v


def I(a):
    return [0]+[x*inv(j+2) % p for j, x in enumerate(a)]


def affine(a, b, v, w, y):
    return ((b-y)*v+(y-a)*w)*inv(b-a) % p


def densities(a, c):
    L = [0, a*a*inv(4) % p, -a*inv(2) % p, inv(4)]
    Lc = mul([-c, 1], L)
    Q = [(x-y) % p for x,y in zip(Lc, I(L))]
    return Q, I(Q), I(Lc)


def al(a, c, Q, phi):
    v, w = (ev(phi,n)*inv(ev(Q,n)) % p for n in (a,c))
    return lambda y: affine(a,c,v,w,y)


def data(a,c,d,u,t,Q,phi):
    lam = al(a,c,Q,phi)
    def B(y):
        return (ev(phi,y)-lam(y)*ev(Q,y)) % p
    def R(y):
        return -(y*(a-u)*(a-t)+(y-a)*u*t)*inv(4*t*(a-2*u)) % p
    def P(y):
        return (y-1)*(y-a)*(y-c) % p
    def e(y):
        return 4*R(y)*B(y)*inv(y*(y-a)*P(y)) % p
    return B(d), P(d)*affine(u,t,e(u),e(t),d) % p


factors = [[], [], []]
for a,c,d,u,t in permutations(roots,5):
    Q, A, B = densities(a,c)
    v,w=data(a,c,d,u,t,Q,A)
    z,k=data(a,c,d,u,t,Q,B)
    factors[0].append(((d-a*inv(2))*w-(1-a*inv(2*t))*v) % p)
    factors[1].append((v*k-z*w) % p)

for a,c in permutations(roots,2):
    Q,A,_=densities(a,c)
    factors[2].append(al(a,c,Q,A)(1))


def product(values):
    v = 1
    for x in values:
        assert x
        v = v*x % p
    return v


out = [(len(v),product(v)) for v in factors]
assert out == [(120,57),(120,53),(20,58)]
print(p, out)
