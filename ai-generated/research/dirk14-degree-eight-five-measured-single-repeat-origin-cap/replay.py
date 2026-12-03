import sympy as S

T,s,y,a,b,w1,w2,t1,t2=S.symbols("T s y a b w1 w2 t1 t2")
V=S.Matrix([[s,y],[s*s,y*y]])
assert S.factor(V.det())==s*y*(y-s)
assert S.simplify((V.inv()*(V*S.Matrix([a,b])))-S.Matrix([a,b]))==S.zeros(2,1)
assert (w1*t1+w2*t2).subs(w2,-w1)==w1*t1-w1*t2
print("The actual singleton-origin primitive kills both numerical taps; opposite shares turn the mark into the same zero.")

p=T-s
q=(T-s)*(T-y)
assert S.expand(S.integrate(p,(T,0,s))+s*s/2)==0
assert S.expand(S.integrate(q,(T,0,s)).subs(y,3*s)-4*s**3/3)==0
print("Both actual pre-origin repeat timings force zero pool with their nonzero primitive.")
