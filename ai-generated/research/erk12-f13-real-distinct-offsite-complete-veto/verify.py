"""Characteristic-zero ortho-kernel and scalar-leading-offset checks."""
import sympy as S
x=S.symbols("x")
w=x*(1-x)
J=x**5-S.Rational(5,2)*x**4+S.Rational(25,11)*x**3-S.Rational(10,11)*x**2+S.Rational(5,33)*x-S.Rational(1,132)
def i(p):
    return sum(v/(k[0]+1)for k,v in S.Poly(S.expand(p),x).terms())
a=[i(w*x**j) for j in range(12)]
H=S.Matrix([[a[j+k]for k in range(7)]for j in range(4)])
assert H.rank()==4
J4=x**4-2*x**3+S.Rational(4,3)*x**2-x/3+S.Rational(1,42)
assert S.gcd(J4,J)==1
q=H.nullspace()
def coeff(p,n=7):return S.Matrix([S.Poly(p,x).nth(k)for k in range(n)])
V=S.Matrix.hstack(coeff(J4),coeff(J),coeff(x*J))
assert V.rank()==3 and H*V==S.zeros(4,3)
assert all(V.row_join(v).rank()==3 for v in q)
assert len(S.Poly(J,x).intervals(inf=0,sup=1))==5
Xi=i(w*J**2)
assert Xi==i(w*x**5*J)>0
assert [i(w*x**j*x*x*J)for j in range(4)]==[0,0,0,Xi]
h=S.Rational(1,2)
assert J.subs(x,h)==0
K=x*(x-S.Rational(1,2))*(x-S.Rational(1,9))*S.prod(x-j for j in (-3,2,4,6))
u,v=S.symbols("u v")
assert S.Poly((1-x)*x**4*K,x).nth(12)==-1
assert S.Poly((1-x)*x**3*K*(u+v*x),x).nth(12)==-v
print("exact w-kernel through degree six; all five simple Jacobi roots")
print("exact Jacobi norm and both signed degree-twelve corrections",Xi)
