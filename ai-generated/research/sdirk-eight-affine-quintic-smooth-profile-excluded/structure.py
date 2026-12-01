"""Rational kernels for the genuine occupied-hole identity and the singular/coprime split."""
import sympy as sy
X,Y,Z=sy.symbols('X Y Z')
def integ(f):return sy.Poly(f,X).integrate().eval(1)-sy.Poly(f,X).integrate().eval(0)
def primitive(f):
 f=sy.Poly(f,X);return sy.expand(sum(a*sum(X**i/sy.Integer(j-i) for i in range(j)) for (j,),a in f.terms()))
ell=[sy.Poly(sy.legendre(n,2*X-1),X).monic().as_expr() for n in range(6)]
h=[integ(f*f) for f in ell];K=sum(ell[i]*ell[i].subs(X,Z)/h[i] for i in range(4))
assert h[:4]==[1,sy.Rational(1,12),sy.Rational(1,180),sy.Rational(1,2800)]
assert all(sy.expand(integ(X**j*K)-Z**j)==0 for j in range(4))
assert sy.expand((X-Z)*K-(ell[4]*ell[3].subs(X,Z)-ell[3]*ell[4].subs(X,Z))/h[3])==0
assert sy.expand(ell[3]*primitive(ell[4])-ell[4]*primitive(ell[3])-h[3])==0
a,b,eta=sy.symbols('a b eta');P=a+b*X;S=P*ell[4]+eta*ell[3]
assert sy.expand(primitive(S)-P*primitive(ell[4])-eta*primitive(ell[3]))==0
assert sy.expand(S*primitive(ell[4])-ell[4]*primitive(S)-eta*h[3])==0
print('degree-3 reproducing kernel and full marked C4 formula; squared norms',*h[:4])
print('adjacent monic Wronskian is 1/2800; singular quintic exactly the affine multiple of monic L4')
