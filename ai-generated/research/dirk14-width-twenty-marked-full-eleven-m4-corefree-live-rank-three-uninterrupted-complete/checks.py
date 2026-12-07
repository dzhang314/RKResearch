import sys
import sympy as S

mode = sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
m,A,B,C,D = S.symbols("m A B C D")
E = S.Poly((m-1-C)*((m-D)*(m-A)+B*(m-C))-m*(m-A)*(m-1-A),m)
assert E.degree() <= 2
assert S.expand(E.nth(0)-(C+1)*(B*C-A*D))==0
assert S.expand(E.nth(2)-(A+B-C-D))==0
assert S.expand(E.nth(1).subs({C:-1,D:A+B+1})-(A+1)*B)==0
assert S.expand(E.as_expr().subs({C:-1,B:0,D:A+1}))==0
assert S.expand(E.as_expr().subs({A:5,B:0,C:-1,D:6}))==0
print("six-node two-row moment compatibility coefficients verified")
x,s=S.symbols("x s")
def J(f):
    if mode=="direct":
        p=S.integrate(f,x)
        return p-p.subs(x,0)
    return sum(c*x**(k+1)/(k+1) for (k,),c in S.Poly(f,x).terms())
for k in range(7):
    n=lambda l:S.rf(2,l)/S.rf(2-s,l)
    assert S.cancel((k+2-s)*n(k+1)-(k+2)*n(k))==0
ends=[S.Rational(1,1260),S.Rational(1,396),S.Rational(1,198),S.Rational(7,858),S.Rational(5,429)]
for j,end in zip(range(4,9),ends):
    if mode=="standard":
        F=S.Poly(sum(S.rf(-4,k)*S.rf(j+3,k)/(S.rf(2,k)*S.factorial(k))*x**k for k in range(5)),x).monic().as_expr()
    else:
        # Fixed rational coefficient table independently from the hypergeometric formula.
        table={4:(1,-14,56,-84,42),5:(1,-16,72,-120,66),6:(1,-18,90,-165,99),7:(1,-20,110,-220,143),8:(5,-110,660,-1430,1001)}
        F=sum(S.Rational(c,table[j][-1])*x**k for k,c in enumerate(table[j]))
    H=J(x*F)
    assert H.subs(x,1)==end
    assert F.subs(x,1)!=0
    Fstar=S.cancel(H/x**2)
    assert S.expand(x*S.diff(Fstar,x)+2*Fstar-F)==0
    assert S.expand(x*(1-x)*S.diff(Fstar,x,2)+(3-j*x)*S.diff(Fstar,x)+4*(j+3)*Fstar)==0
    coeff=lambda k: S.Poly(F,x).nth(k)
    Bstar=sum(coeff(k)*S.rf(2,k)/S.rf(3-s,k)*x**k for k in range(5))
    assert S.cancel(x*(1-x)*S.diff(Bstar,x,2)+(3-s-j*x)*S.diff(Bstar,x)+4*(j+3)*Bstar)==0
    for l,offset in ((0,2-s),(1,2)):
        expected=sum(coeff(k)*S.rf(2,k+l)/S.rf(2-s,k+l)*x**k for k in range(5))
        assert S.cancel((x*S.diff(Bstar,x)+offset*Bstar)/(2-s)-expected)==0
print("five finite shapes: exact dead-head and sixth repeated-root ODEs, endpoint primitives verified")
