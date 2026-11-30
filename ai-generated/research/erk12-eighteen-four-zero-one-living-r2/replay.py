"""Exact coefficient and split-field ratio checks for the localized reverse."""
import sympy as S

x, y, z, v, d = S.symbols("x y z v d")
H = 3*y - 2*z
A = 4*y
B = 6*z*(z-y)
C = x*x*(3*y-2*x)*v + (6*y-4)*d
D = 4*(H*y*y + y*(y-z)*(x-y))
E = 4*H*z*(z*z-y*y)
F = H*(x*x*(2*y*y-x*x)*v + (4*y*y-2)*d)
G = -4*y*y*H - 8*y*y*(x-y)
I = 2*H*(z*z*(2*z-3*y) + y*y*z)
J = -y*y*H*(x*x*v + 2*d)
p = 3*x*y-3*x*z-5*y*z+4*z*z
q = 3*x*y+y*z-2*z*z


def check(a, b):
    assert S.expand(a-b) == 0


check(A*E-D*B, 8*y*z*(y-z)*p)
check(A*I-G*B, -16*y*z*(y-z)*q)
check(3*y*p-(3*y-3*z)*q, -3*z*(2*y-z)*H)
det = S.det(S.Matrix([[A,B,C],[D,E,F],[G,I,J]]))
check(det.subs(d, 0), -48*v*x*x*y*y*z*(x-y)*(x-z)**2*(y-z)*H)
for clock, defect, response in [
    (0, 0, 0),
    (1, -v/2, 0),
    (y, 0, -y*y*v/4),
    (z, 0, z*z*(2*z-3*y)*v/(4*y)),
]:
    for left, right in [(A,C),(D,F),(G,J)]:
        check((left*response+right).subs({x: clock, d: defect}), 0)
prime = 181
assert S.isprime(prime)
P = 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
roots = [i for i in range(prime) if P.subs(x, i) % prime == 0]
assert roots == [52,81,91,101,130]
check(P.subs(x, 1-x), -P)
assert P.subs(x, S.Rational(1,2)) == 0
labels = [1, *roots, 5*pow(12,-1,prime)%prime]
assert len(set(labels)) == 7 and all(labels)
assert [(a,b) for a in labels for b in labels if 2*a % prime == b] == [(91,1)]
print("three cleared reverse identities and all four legal receiver candidates")
print("mod 181: only nonzero doubling 1/2 -> 1")
