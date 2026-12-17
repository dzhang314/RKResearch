#!/usr/bin/env python3
"""Fixed fourth refunds with two known exceptional clocks."""
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv

assert len(argv) == 2, "pass tracked dirk14-external-clock-replay.py"
path = Path(argv[1]).resolve()
assert sha256(path.read_bytes()).hexdigest() == "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d"
provider = run_path(str(path))
p, S = 100279, [26138,39768,49844,50436,60512,74142]
inv, hull, _, card, J, *_ = provider["helpers"](p,S)
def weight(T,x):
    return inv(prod(x-y for y in T if y!=x))
middle, early, masked = [], [], []
guards = [1,1,1,1]
for R in combinations(S,4):
    K = hull([0,*R])
    v = {x:J(K,x) for x in R}
    assert all(v.values())
    guards[0] = guards[0]*prod(v.values()) % p
    for pair in combinations([0,*[x for x in S if x not in R]],2):
        tau,rho = pair
        r = {x:(x-tau)*(x-rho)*inv(v[x]) % p for x in R}
        assert all(r.values())
        guards[1] = guards[1]*prod(r.values()) % p
        h = {x:inv(r[x]) for x in R}
        for x,y in combinations(R,2):
            Q = hull([0,x,y])
            a,b = J(Q,x),J(Q,y)
            assert a and b
            guards[2] = guards[2]*a*b % p
            u = (a*r[x]-b*r[y]) % p
            assert u,(R,pair,x,y)
            middle.append(u)
        for last in R:
            T = tuple(x for x in R if x!=last)
            W = {i:weight(T,i) for i in T}
            for x in T:
                for t in (i for i in S if i not in T):
                    Q = hull([0,x,t])
                    a,b = J(Q,t),J(Q,x)
                    assert a and b
                    guards[3] = guards[3]*a*b % p
                    vals = {i:h[i] for i in T}
                    vals[t] = a*inv(b)*h[x] % p
                    cards = {i:card([0,*T,t],i) for i in vals}
                    fit = [sum(vals[i]*cards[i][j] for i in vals) % p for j in range(5)]
                    u = sum(W[i]*r[i]*J(fit,i) for i in T) % p
                    assert u,(R,pair,last,x,t)
                    early.append(u)
                    for sigma in pair:
                        mask_fit = [((fit[j-1] if j else 0)
                                     -sigma*(fit[j] if j<len(fit) else 0)) % p
                                    for j in range(6)]
                        u = sum(W[i]*r[i]*J(mask_fit,i)*inv(i-sigma) for i in T) % p
                        assert u,(R,pair,last,x,t,sigma)
                        masked.append(u)
counts = [len(middle),len(early),len(masked)]
products = [prod(middle)%p,prod(early)%p,prod(masked)%p]
assert (counts,products,guards) == ([270,1620,3240],[6306,50583,93309],
                                   [22445,86043,19518,24662])
print("either-origin single support, two-exception fourth refunds:",p,counts,products,guards)
