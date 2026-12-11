import sympy as S

b, g, s1, sy, sz, y, T = S.symbols("b g s1 sy sz y T", nonzero=True)
# I: its half-clock is y=1 and the repeated host has normalized clock 2.
sol = S.solve((s1+2*sy-2*b, s1+4*sy-8*b/3+2*g/3), (s1,sy))
assert S.cancel(sol[sy]-(b-g)/3) == 0
# III: the true entering 1-sum equals -2g and z=2y.
sol = S.solve((y*sy+2*y*sz-2*y**2*b-2*g,
               y**2*sy+4*y**2*sz-8*y**3*b/3-4*y*g/3), (sy,sz))
assert S.cancel(y**3*sol[sz]-(y**2/3)*(y**2*b-g)) == 0
# II: its half-clock is y=1/2; T=b+2d is the direct incoming moment.
sol = S.solve((s1+sy/2-T/2, s1+sy/4-T/3+4*g/3), (s1,sy))
assert S.cancel((sol[s1]+2*g)/8-(T/4-g)/12) == 0
print("all three reverse breaks have the same effective weighted calibration")

x, V, W, s, D = S.symbols("x V W s D")
f = x**2*(2-x)
k = x**2*(x-1)*(3*x-7)/3
taps = S.solve((s+D-(x**2-V)/2, s+2*D-(x**3-V)/3), (s,D))
third = taps[s]+4*taps[D]-(x**4+(x-2)*V)/4
assert S.cancel(third+(x-2)*(V-f)/4) == 0
assert S.cancel((1-x)*f-taps[s].subs(V,f)-k) == 0
assert S.cancel(((1-x)*V-taps[s]).subs(x,2)+(V+4)/3) == 0
assert S.cancel((taps[s]+8*taps[D]-x**5/5-3*V/5).subs(x,2)
                -(V+4)/15) == 0
assert S.cancel((taps[s]+8*taps[D]).subs(V,f)
                -(x**5+(x*x+x-3)*f-k)/5) == 0
print("effective homogeneous taps, old-host line, and new harmonic read agree exactly")

z = S.symbols("z")
M = [1, (x**2-V)/2, (x**3-V)/3, (x**4+(x-2)*V)/4,
     (x**5+(x*x+x-3)*V-W)/5]
X = S.symbols("X")
def image(poly):
    pp = S.Poly(poly, X)
    return sum(pp.nth(j)*M[j] for j in range(1,5))
K1 = image(X**2*(X-2)**2)+W-(1-x)*V
K2 = image(X*(X-2)*(X-1)*(X-z))
assert S.cancel(15*K1-((3*x*x+3*x-14)*V+12*W+3*x**5-15*x**4+20*x**3)) == 0
assert S.cancel(K1+4*K2-(x-z)*(x-2)*(V-f)) == 0
print("the two true prefix-zero advances give the identical seventh-row harmonic conditions")
