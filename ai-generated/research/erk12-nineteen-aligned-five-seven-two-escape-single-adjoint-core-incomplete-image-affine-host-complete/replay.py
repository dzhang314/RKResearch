import sympy as S

X = S.symbols("X")
f = X**2*(2-X)
k = X**2*(X-1)*(3*X-7)/3
f0 = X**2*(X-2)**2
J0 = S.integrate(f0,(X,0,X))
for p, R, g in (
    (f0, X-2, 0),
    (J0, (3*X**2+3*X-14)/15, S.Rational(4,5)),
    (X*f0, X*(X-2), 0),
):
    assert S.expand(p+f*R+g*k) == 0
    assert S.expand(p.subs(X,2)-4*R.subs(X,2)) == 0
    assert S.expand(g-3*R.subs(X,2)) == 0
print("the three seed models obey every auxiliary harmonic read identically")

P, R, W, m0, m1 = S.symbols("P R W m0 m1")
sol = S.solve((-P*m0+(R-P)*m1+P*W,
               P**2*m0+(R-P)**2*m1-P**2*W), (m0,m1))
assert S.cancel(sol[m0]-W) == 0 and S.cancel(sol[m1]) == 0
print("at a square root the two paid moments force the active pool zero and quiet pool fixed")
