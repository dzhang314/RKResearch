#!/usr/bin/env python3
"""Fixed proper-clock cofactors in the bilateral one-cubic-live-origin chart."""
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
for p, S, expected in (
    (1237, [184,435,507,731,803,1054], [287,664]),
    (100279, [26138,39768,49844,50436,60512,74142], [73210,25633]),
):
    inv, hull, _, card, J, *_ = provider["helpers"](p,S)
    triples, masks = [], []
    def cofactor(nodes, x):
        return inv(prod(x-y for y in nodes if y != x))
    for R in combinations(S,4):
        K = hull([0,*R])
        values = {x: J(K,x) for x in R}
        assert all(values.values())
        cards = {x: card([0,*R],x) for x in R}
        fit = [sum(values[x]*cards[x][j] for x in R) % p for j in range(5)]
        ratio = {x: J(fit,x)*inv(values[x]) % p for x in R}
        for Q in combinations(R,3):
            u = sum(ratio[x]*cofactor(Q,x) for x in Q) % p
            assert u, (p,R,Q)
            triples.append(u)
        for sigma in (0,*[x for x in S if x not in R]):
            u = sum((x-sigma)*ratio[x]*cofactor(R,x) for x in R) % p
            assert u, (p,R,sigma)
            masks.append(u)
    counts = [len(triples),len(masks)]
    products = [prod(triples)%p,prod(masks)%p]
    assert counts == [60,45] and products == expected
    print("bilateral single-support, two-exception seventh:",p,counts,products)
