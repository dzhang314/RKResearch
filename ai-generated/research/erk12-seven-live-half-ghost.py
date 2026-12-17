"""Only new exact guard for the distinct seven-live arm."""
from sympy import Poly, symbols
X = symbols("X")
p = 113
inv = lambda v: pow(int(v) % p, -1, p)
D = lambda s: 132*s**5-330*s**4+300*s**3-120*s*s+20*s-1
roots = [z for z in range(p) if D(z) % p == 0]
assert roots == [7,21,57,93,107] and 132 % p
assert all(Poly(D(X),X,modulus=p).diff().eval(z) for z in roots)
h = inv(2)
Q = Poly(5*X**2-5*X+1,X,modulus=p)
out = []
for z in roots:
    F = Poly(z*X*D(z*X),X,modulus=p)
    fr = F.rem(Q)
    b, avg = int(fr.nth(1)), int(fr.eval(h))
    assert F.eval(h)
    k = h**3*(h-1)**3*inv(6)*inv(F.eval(h)) % p
    T0 = (25*k*b + h*(-2*inv(3)-500*k*avg)) % p
    out.append(T0)
assert out == [63,57,97,64,64]
print("seven-live half-ghost T*(0)", out)
