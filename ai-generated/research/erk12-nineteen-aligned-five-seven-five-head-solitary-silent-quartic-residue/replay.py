from itertools import permutations
from math import prod

p = 181
roots = [52,81,91,101,130]

def D(x):
    return (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1) % p

assert 132 % p and len(set(roots)) == 5
assert all(x not in (0,1) and D(x) == 0 for x in roots)
vals = []
for x, rho in permutations(roots, 2):
    rest = [z for z in roots if z not in (x,rho)]
    vals.append((8*prod(x-z for z in rest) + 4*prod(x-2*z for z in rest)) % p)
assert len(vals) == 20 and all(vals) and prod(vals) % p == 78
print("EXACT: twenty fixed omitted/missed cubic guards, cleared product 78 modulo 181")
