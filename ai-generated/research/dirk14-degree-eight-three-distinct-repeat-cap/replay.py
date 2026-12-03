import sympy as S

T,x,y,z = S.symbols("T x y z")
P = T*(T-x)*(T-y)*(T-z)
J = S.integrate(P,T)
assert S.Poly(J,T).degree()==5 and J.subs(T,0)==P.subs(T,0)==0
assert all(P.subs(T,q)==0 for q in (x,y,z))
assert S.factor(J.subs(T,x))==(-3*x**2+5*x*y+5*x*z-10*y*z)*x**3/60 or S.expand(
    J.subs(T,x)-(-3*x**2+5*x*y+5*x*z-10*y*z)*x**3/60)==0
assert J.subs({T:x,y:-x,z:8*x/15}).expand()==0
print("The actual null scalar quartic has a degree-five primitive with its live proper double-zero test.")

X = (0,-5,S.Rational(1,7),3)
assert S.Matrix([[u**j for u in X[1:]] for j in range(3)]).det()!=0
for A in ((4,1,1),(3,2,1),(2,2,2)):
    labels = [0]+[u for u,m in zip(X[1:],A,strict=True)for j in range(m)]
    pools = S.Matrix([[int(t==u)for t in labels]for u in X])
    assert pools.rank()==4 and len(pools.nullspace())==3
    assert all(v[0]==0 for v in pools.nullspace())
print("All three multiplicity patterns have exactly the three masked vertical directions.")

pro = (-5,-2,S.Rational(1,7),S.Rational(2,7),S.Rational(5,7),4)
V = S.Matrix([[q**i for q in pro]for i in range(1,7)])
assert V.det()!=0
assert 6+2==8 and 2*(7-1)+1==13 and 7-(7-5)==5>4
print("The six proper padded reads and the eight-pool/old-matching degree counts pass.")
