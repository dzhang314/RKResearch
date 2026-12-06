"""Exact small algebra for the zero-residual and exceptional-donor dispatch."""
import sys
import sympy as s
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
x,r,sg,a,b,l0,l1,k,d=s.symbols("x rho sigma a b l0 l1 k d")
L6=s.legendre(6,2*x-1); L7=s.legendre(7,2*x-1)
D=s.expand(s.diff(L7,x)/56)
E=s.cancel((L6+L7)/x)
want=14+42*x+504*x*x+7308*x**3+111636*x**4
if mode=="standard":
    assert s.series(E/D,x,0,5).removeO()==want
else:
    v=s.expand(E-D*want)
    assert all(s.Poly(v,x).nth(j)==0 for j in range(5))
assert 504*111636-7308**2==2857680
# Affine pole interpolation's first three coefficient equations.
W=s.Symbol("w1")*x+s.Symbol("w4")*x**4+s.Symbol("w5")*x**5+x**6
V=s.expand(((x-r)*W-k*x**5)/x)
v0=s.Poly(V,x).nth(0); v1=s.Poly(V,x).nth(1); v2=s.Poly(V,x).nth(2)
assert v0==-r*s.Symbol("w1") and v1==s.Symbol("w1") and v2==0
# Scale the terminal quotient so its constant equation has already been paid.
assert s.Poly(-D*(x-r),x).nth(0)==r
assert s.Poly(-D*(x-r),x).nth(1)==-1-27*r
assert s.Poly(-D*(x-r),x).nth(2)==27+225*r
assert s.cancel((-r-sg)/sg+1+27*r-r*(27*sg-1)/sg)==0
assert s.cancel(1/sg-(27+225*r)).subs(sg,s.Rational(1,27))==-225*r
# Direct differentiation in the R=x branch.
w=s.symbols("w0:5")
W=sum(w[i]*x**i for i in range(5)); P=x*W; S3=x**2*(a*x+b); L=l1*x+l0
def J(p):
    if mode=="standard":
        f=s.integrate(p,x); return f-f.subs(x,0)
    return sum(c*x**(pwr[0]+1)/s.Integer(pwr[0]+1)
               for pwr,c in s.Poly(p,x).terms())
D2=s.diff(W*S3-(J(x*P)-L*J(P)),x,2)
expr=x**2*(a*x+b)*s.diff(W,x,2)+((6*a-1+l1)*x**2+(4*b+l0)*x)*s.diff(W,x)+((6*a-2+3*l1)*x+2*b+l0)*W
assert s.expand(D2-expr)==0
assert s.expand(s.Poly(expr,x).nth(0)-w[0]*(2*b+l0))==0
expr=s.cancel(expr.subs({l0:-2*b,l1:s.Rational(6,7)-6*a})/x)
for i in range(4):
    target=(i-4)*(a*(i+3)-s.Rational(1,7))*w[i]+b*(i+1)*(i+2)*w[i+1]
    assert s.expand(s.Poly(expr,x).nth(i)-target)==0
assert s.Poly(expr,x).nth(4)==0
# Triple-root scalar recurrence in the exceptional sixth case.
W=x*(x-3*d)**3; S2=x*(x-3*d)/6
assert s.expand(J((x-d)*W)-W*S2)==0
assert s.expand(J(W).subs(x,3*d))!=0
assert all(s.expand(s.diff(J(W),x,j).subs(x,3*d))==0 for j in (1,2))
print("Verified the scalar-line Taylor obstruction, affine-pole coefficients, quartic transfer and exceptional-donor primitives.")
