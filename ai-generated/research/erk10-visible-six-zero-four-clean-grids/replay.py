import sympy as s
x,a=s.symbols('x a')
A=462*x**5-1260*x**4+1260*x**3-560*x*x+105*x-6
B=126*x**4-280*x**3+210*x*x-60*x+5
F=84672*x**8-282240*x**7+388080*x**6-287280*x**5+125090*x**4-32760*x**3+5040*x*x-420*x+15
for f in A,B:
    assert all(s.integrate(x**(k+1)*f,(x,0,1))==0 for k in range(4))
assert s.resultant(A,B,x)==964197696
assert s.expand(A*B.subs(x,2*x)-A.subs(x,2*x)*B+11*x*F)==0
assert s.Poly(F,x).is_irreducible
P=A+a*B
assert s.cancel(s.integrate(P,(x,0,1))/P.subs(x,0)-(6*a-5)/(30*(5*a-6)))==0
seq=s.sturm(F,x)
def variation(v):
    if v in (s.oo,-s.oo):
        signs=[s.sign(s.LC(g,x))*(-1 if v==-s.oo else 1)**s.degree(g,x) for g in seq]
    else:
        signs=[s.sign(g.subs(x,v)) for g in seq]
    assert 0 not in signs
    return sum(1 for i,j in zip(signs,signs[1:]) if i!=j)
xs=[-s.oo]+[s.Rational(k,1000) for k in (260,261,475,476,694,695,937,938)]+[s.oo]
v=[variation(z) for z in xs]
assert v==[6,6,5,5,4,4,3,3,2,2]
print("Jacobi resultant 964197696; irreducible octic; Sturm variations",v)
