from sympy import Poly, QQ, Symbol, gcd, resultant

t = Symbol("t")


def d5(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x**2 + 20*x - 1


f = Poly(d5(4*t), t, domain=QQ)
g = Poly(8*d5(3*t) - 9*d5(2*t), t, domain=QQ)
assert (f.degree(), g.degree()) == (5, 5)
assert gcd(f, g).is_one
assert resultant(f, g) == 50492780135892438220800000
print("late q-first singular-nine fixed/marker quintics: resultant 50492780135892438220800000")
