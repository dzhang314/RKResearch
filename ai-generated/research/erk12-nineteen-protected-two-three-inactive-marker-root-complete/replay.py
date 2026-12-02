from fractions import Fraction
import sympy as s

t, P, Z, q, psi, f, y = s.symbols("t P Z q psi f y")
kappa = P*(Z-1)*(Z-t)/((P-1)*(P-t))
c1 = s.factor((Z*(t-Z)-kappa*(t-P))/(t-1))
ct = s.factor(psi*(Z*(Z-1)-kappa*(P-1))/(t-1))
cP = kappa*f
assert s.factor(c1-(Z-t)*(Z-P)/((t-1)*(P-1))) == 0
assert s.factor(ct-psi*t*(Z-1)*(P-Z)/((t-1)*(P-t))) == 0

nodes = [s.S(1), t, P, Z, q]
deriv = lambda z: s.prod(z-x for x in nodes if x != z)
for power in range(4):
    assert s.factor(sum(x**power/deriv(x) for x in nodes)) == 0
assert s.factor(t*ct*deriv(t)/(c1*deriv(s.S(1)))
                -psi*t*t*(t-q)/(1-q)) == 0
assert s.factor(P*cP*deriv(P)/(c1*deriv(s.S(1)))
                -f*P*P*(P-q)/(1-q)) == 0
assert s.integrate(y*y*(y-q), (y, 0, q)) == -q**4/12
for m in range(1, 5):
    assert s.integrate(s.diff(y*y**m, y), (y, 0, q)) == q**(m+1)

# Reflex integral for grade-six input monomials, and the orientation factor.
x = s.symbols("x")
for g in range(7):
    current = x**g
    for k in range(1, 6):
        current = s.integrate(current, x)
        for r in range(6-k):
            lhs = s.integrate((1-x)**r*current, (x, 0, 1))
            rhs = Fraction(s.factorial(r), s.factorial(r+k))*s.integrate(
                (1-x)**(r+k)*x**g, (x, 0, 1))
            assert lhs == rhs
A, B = s.symbols("A B")
int_q = s.integrate(y*(y-q)*(A*y+B)**2, (y, 0, q))
int_1 = s.integrate(x*(x-1)*(A*q*x+B)**2, (x, 0, 1))
assert s.factor(int_q-q**3*int_1) == 0
print("inactive occupied pole: exact scalar transfer and both adjacent-edge identities")
