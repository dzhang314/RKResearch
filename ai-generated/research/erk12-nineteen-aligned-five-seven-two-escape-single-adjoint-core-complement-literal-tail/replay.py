from math import isqrt

p = 491
assert all(p % j for j in range(2, isqrt(p) + 1))

def D(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x*x + 20*x - 1

def Dp(x):
    return 660*x**4 - 1320*x**3 + 900*x*x - 240*x + 20

roots = tuple(x for x in range(p) if D(x) % p == 0)
assert roots == (45, 232, 246, 260, 447)
assert 132 % p and D(0) % p and D(1) % p
assert all(Dp(x) % p for x in roots)
halves = tuple((1 + x) * pow(2, -1, p) % p for x in roots)
assert halves == (23, 362, 369, 376, 224)
assert not set(halves).intersection(roots + (0, 1))
print("five fixed host residues:", *roots)
print("five reflected-half residues:", *halves)
print("all five half-clocks avoid the seven fixed Lobatto nodes")
