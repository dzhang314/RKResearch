from sympy import Poly, QQ, cancel, fraction, gcd, integrate, resultant, symbols

X, e = symbols("X e")


def d5(v):
    return 132*v**5-330*v**4+300*v**3-120*v**2+20*v-1


def f(v):
    return v*d5(v)


p = cancel((f(X)-f(e))/(X-e))
assert fraction(p)[1] == 1
j = cancel(integrate(p,(X,0,e)))
n = e*(3234*e**5-7535*e**4+6250*e**3-2200*e**2+300*e-10)
assert j == Poly(n/10,e,domain=QQ).as_expr()
assert gcd(Poly(n,e),Poly(d5(e),e)).is_one
assert resultant(Poly(n,e),Poly(d5(e),e)) == 1378957665624
print("nonzero fixed-root omitted primitive: exact QQ resultant 1378957665624")
