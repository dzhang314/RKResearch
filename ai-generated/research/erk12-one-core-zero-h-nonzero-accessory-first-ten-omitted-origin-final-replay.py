from hashlib import sha256
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import sys

prior = Path(sys.argv[1])
source = prior.read_bytes()
assert sha256(source).hexdigest() == "6e93de410ffc2e307398e5f8998030600288c78255bea2dcf91583414dbc152c"
sys.argv = [str(prior), *sys.argv[2:]]
old = {"__name__": "__main__", "__file__": str(prior)}
exec(compile(source, str(prior), "exec"), old)

p = 239
shared = old["old"]
assert shared["p"] == p
roots = shared["split"](p, [61,99,120,141,179])
forms, poly, integral = old["forms"], shared["poly"], shared["integral"]
inv = lambda x: pow(x % p, -1, p)
D5 = lambda x: 132*prod(x-y for y in roots) % p
JF = lambda y: integral(poly((0,0,2,2)), y)
flip = lambda x: (1-x) % p
orders = list(permutations(range(5),3))

def inputs(a,c,u,t,b,r):
    den = (a-u)*(a-t)+u*t
    if not den%p:
        return None
    d = a*u*t*inv(den)%p
    es = [(1-y)%p for y in (c,u,t,b) if y != r]
    es.append((1-d)%p)
    if r is not None:
        assert r != c
        if not a*prod(a-y for y in (c,d,u,t))%p:
            return None
        J,G,_ = forms(a,c,d,p,(a,c,d,u,t))
        j,g = J(r),G(r)
        def Q(y):
            return (J(y)*g-j*G(y))*inv((y-a)*(y-d)*(y-r))%p
        x,y = [z for z in range(1,8) if z not in (a,d,r)][:2]
        beta = (Q(y)-Q(x))*inv(y-x)%p
        if not beta:
            return None
        es.append((1-x+Q(x)*inv(beta))%p)
    assert len(es) == 5
    return es if len(set(es)) == 5 else None

def probe(q,x,y):
    if not (q*x*y*(q-x)*(q-y)*(x-y)*(x-2*q)*(y-2*q)*D5(2*q))%p:
        return 0
    x,y = x*inv(q)%p,y*inv(q)%p
    G = lambda Y: D5(q*Y)*inv(D5(2*q))%p
    P4 = poly((0,1,2,x))
    JP = lambda Y: integral(P4,Y)
    co = inv(x*x*(x-2)**2)
    def row(J):
        j2 = J(2)
        def L(Y):
            return (J(Y)-j2*G(Y))%p
        return L(y), ((x-y)*L(1)+(y-1)*L(x)*co)%p
    a,b = row(JF)
    c,d = row(JP)
    return (a*d-b*c)%p

values, fallback = [[],[]], [0,0]
for a,c,u,t,b in shared["proper_roles"](roots):
    for r in (None,u,t,b):
        if r is None and c>b:
            continue
        i = int(r is not None)
        e = inputs(a,c,u,t,b,r)
        ec = inputs(*map(flip,(a,c,u,t,b)),None if r is None else flip(r))
        for js in orders:
            v = probe(*(e[j] for j in js)) if e is not None else 0
            if not v:
                assert ec is not None
                v = probe(*(ec[j] for j in js))
                fallback[i] += 1
            assert v, (a,c,u,t,b,r,js)
            values[i].append(v)

counts = [len(v) for v in values]
products = [prod(v)%p for v in values]
assert (counts,products,fallback) == ([1800,10800],[34,182],[6,364])
print("distinct-ten omitted-origin final",p,counts,products,fallback)
