from math import prod

p = 181
roots = [52,81,91,101,130]

def D(x):
    return (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1) % p

assert 132 % p and len(set(roots)) == 5
assert all(x not in (0,1) and D(x) == 0 for x in roots)
vals = [(16*prod(x-z for z in roots if z != x)
         +4*prod(x-2*z for z in roots if z != x)) % p for x in roots]
assert all(vals) and prod(vals) % p == 101
print("EXACT: five omitted-quartic early guards, cleared product 101 modulo 181")
