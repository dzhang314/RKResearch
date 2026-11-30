"""Fixed X-weighted Jacobi cubic primitive certificate, exact modulo 2267."""
from itertools import combinations
from math import prod

p = 2267
roots = [412,790,1234,1300,1419]
jacobi = [-6,105,-560,1260,-1260,462]
assert len(set(roots)) == 5 and jacobi[-1] % p
assert all(x and sum(c*pow(x,i,p) for i,c in enumerate(jacobi)) % p == 0 for x in roots)

def hull(xs):
    v = [1]
    for x in xs:
        h = [0]*(len(v)+1)
        for i,c in enumerate(v):
            h[i] -= x*c
            h[i+1] += c
        v = h
    return v

def marked_primitive(rs,x):
    return sum(c*pow(x,k+2,p)*pow(k+2,-1,p) for k,c in enumerate(hull(rs))) % p

receipts = [marked_primitive(rs,x) for x in roots
            for rs in combinations([r for r in roots if r != x],3)]
assert len(receipts) == 20 and prod(receipts) % p == 809
print("fixed Jacobi cubic: all 20 omitted-root primitives, product 809 mod 2267")
