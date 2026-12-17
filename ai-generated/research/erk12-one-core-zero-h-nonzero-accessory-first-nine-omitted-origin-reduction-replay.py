from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

prior = Path(sys.argv[1])
source = prior.read_bytes()
assert sha256(source).hexdigest() == "991a30bc302ed8202185985e6eb22c051e39a42d3bda2cc190cda2a89507fa79"
sys.argv = [str(prior), *sys.argv[2:]]
ns = {"__name__": "__main__", "__file__": str(prior)}
exec(compile(source, str(prior), "exec"), ns)

from itertools import permutations
from math import prod

p = 239
roots = ns["split"](p, [61,99,120,141,179])
repeat, distinct = ns["repeat"], ns["distinct"]
repeat["p"] = p
inv = lambda x: pow(x % p, -1, p)
values = [[],[],[]]
for a,c,u,t,b in permutations(roots):
    Q,f,g = repeat["densities"](a,c)
    l1,l2 = (repeat["al"](a,c,Q,h) for h in (f,g))
    R = lambda y: y*(a-u)*(a-t)+(y-a)*u*t
    ratio = lambda y: R(y)*inv(2*(a-2*u)*(a-2*t)) % p
    z = (l1(a)*(l2(c)-ratio(c))-l1(c)*(l2(a)-ratio(a))) % p
    assert z
    values[0].append(z)

    d = a*u*t*inv((a-u)*(a-t)+u*t) % p
    J,G,_ = distinct["forms"](a,c,d,p,(a,c,d,u,t))
    for x,y in combinations((1,c,u,t,b), 2):
        z = (J(x)*G(y)-J(y)*G(x)) % p
        assert z
        values[1].append(z)

    z = (R(1)*((1-a)*J(1)-(c+d-2)*G(1))
         +(1-c)*(1-d)*2*(a-2*u)*(a-2*t)*G(1)) % p
    assert z
    values[2].append(z)

counts = [len(v) for v in values]
products = [prod(v) % p for v in values]
assert (counts, products) == ([120,1200,120],[81,136,45])
print("omitted-origin reduction",p,counts,products)
