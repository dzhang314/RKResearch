"""The additional reciprocal-clock moment for the affine D mesh."""
import sys
from math import comb,factorial
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,h=s.symbols("x h")
D=1-27*x+225*x*x-825*x**3+1485*x**4-1287*x**5+429*x**6
H=list(map(s.Rational,("1/84","27/455","11/117","4/33","63/440")))
Uexp=[
 [4004,-5291,2244,-341,14],
 [3575,-4895,2145,-335,14],
 [1485,-2145,990,-162,7],
 [165,-255,126,-22,1],
 [240,-402,216,-41,2],
]
Rexp=[
 -s.Rational(143,504)*(46*x-43),
 -s.Rational(11,70)*(162*x-151),
 -s.Rational(11,21)*(77*x-71),
 -2*(26*x-23),
 -s.Rational(273,40)*(9*x-7),
]
for j,sigma in enumerate(range(-7,-2)):
    m=-sigma-2
    def moment(f,k):
        p=s.Poly(s.expand(f),x)
        if mode=="fast":
            return sum(c*s.Rational(factorial(i)*factorial(k),factorial(i+k+1))
                       for (i,),c in p.terms())
        coeff=s.Poly(s.expand(f*(1-x)**k),x).integrate()
        return coeff.eval(1)-coeff.eval(0)
    def op(n):
        if mode=="fast":
            p=s.Poly(s.cancel(s.diff(x**(n+1)*(1-x)**(n+m+1),x,n)/(x*(1-x)**(m+1))),x).monic()
        else:
            gram=s.Matrix(n,n,lambda i,k:moment(x**(i+k+1),m+1))
            coeff=gram.inv()*s.Matrix([-moment(x**(n+i+1),m+1) for i in range(n)])
            p=s.Poly(x**n+sum(coeff[i]*x**i for i in range(n)),x)
        assert all(moment(p.as_expr()*x**(i+1),m+1)==0 for i in range(n))
        return p.as_expr()
    P3,P4=op(3),op(4)
    W=P4+h*P3
    a=moment(D,m)
    f=s.Poly(s.expand(a*W.subs(x,0)-moment(W,m+1)),h)
    assert a==s.Rational(1,56) and f.degree()==1 and f.eval(H[j])==0
    U=s.Poly(W.subs(h,H[j]),x)
    assert U.clear_denoms()[1].primitive()[1].all_coeffs()==Uexp[j] and U.eval(0)!=0
    p=U.as_expr()
    R=Rexp[j]
    if mode=="fast":
        assert s.rem(D*s.invert(x*P3,p,x),p,x)==s.expand(R)
        assert s.degree(s.gcd(R,D,x),x)==0
    else:
        quotient,residual=s.div(D-x*P3*R,p,x)
        assert s.expand(residual)==0 and s.degree(quotient,x)==2
        pole=s.solve(R,x)[0]
        assert s.Poly(D,x).eval(pole)!=0 and s.degree(s.gcd(x*P3,p,x),x)==0
    print(f"sigma {sigma}: fixed affine mesh quartic and coprime pole")
