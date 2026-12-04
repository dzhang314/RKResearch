import sympy as s

x, z, r, a, e, V = s.symbols("x z r a e V")
nodes = (1, 2, z, r)
f = 3*a**3-3*a**2-10*a+(40-15*a)*e
g = 6*a**3-26*a**2+30*a-5*(a-2)**2*e
assert s.factor(s.resultant(f, g, e)) == 5*a*(a**2-6*a+10)*(3*a**2-15*a+20)
assert s.discriminant(3*a**2-15*a+20, a) == -15
assert s.expand((x-2)*x**2*(2-x)+x**2*(x-2)**2) == 0
pools = {k: -1/(5*k*s.prod(k-j for j in nodes if j != k)) for k in nodes}
for i, want in enumerate((0, 0, 0, -s.Rational(1,5), -(3+z+r)/5), start=1):
    assert s.factor(sum(k**i*val for k,val in pools.items())-want) == 0
assert s.factor((z-1)*pools[1]+(r-z)*(r-2)*V*pools[r]-(1-V/r)/(5*(r-1))) == 0
E = x*(x-1)*(x-2)*(x-z)*(x-r)
Hprime = s.cancel(-E/(x-1)+V/r*E/(x-r)-3*(r-1)*E)
assert all(s.expand(Hprime.subs(x,j)) == 0 for j in (0, 2, z))
assert s.Poly(Hprime, x).LC() == 3-3*r
assert s.factor(s.diff(x**2*(x-2)**2*(x-z)**2, x)).has(x-2)
print("Two chronology inlets: local obstruction and full-rank split interpolation verified.")
print("U-first: ninth-contrast eliminant and positive real factors verified.")
print("Clean-first: four-site cardinal moments, marked read, double-zero hull and leading term verified.")
