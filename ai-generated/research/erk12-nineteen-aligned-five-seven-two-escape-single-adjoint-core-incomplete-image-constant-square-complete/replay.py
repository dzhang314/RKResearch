import sympy as S

x, P, C, Q, omega, mass = S.symbols("x P C Q omega mass")
def moment(poly):
    d = S.Poly(S.expand(poly), x)
    return S.expand(d.nth(0)*mass+sum(d.nth(k)*omega*(-P)**k for k in range(1,4)))

v = x+P
assert S.cancel(moment(v**2)-P*moment(v)) == 0
assert moment(v**2*x) == 0
assert S.cancel(moment(C**2*v**2+2*C*v**2*x/Q)-C**2*P*moment(v)) == 0
print("the first three host moments leave only the fourth correction in B w^2")
