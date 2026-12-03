from sympy import Rational as Q, Poly, Symbol, gcd

q = Q(3, 4)
assert (Q(351, 20480) / Q(1, 60)) / Q(459, 512) == Q(39, 34) != q
assert Q(153, 20480) / Q(1, 120) == Q(459, 512)

e, s = Symbol("e"), Symbol("s")
S5 = 5*e/17+Q(75,34)
assert (68*(S5-(Q(9,4)+s))-(20*e-3-68*s)).expand()==0
h0 = 116*s**2-103*s-9
p = 20*e-3-68*s
assert all(gcd(Poly(h0,s),Poly(p.subs(e,v),s)).is_one for v in (0,1,q,s))
print("silent active shared: affine origin debit and all four tenth-contrast gcds exact")
