import sys
import sympy as S
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
x=S.symbols("x")
table={4:(1,-14,56,-84,42),5:(1,-16,72,-120,66),6:(1,-18,90,-165,99),7:(1,-20,110,-220,143),8:(5,-110,660,-1430,1001)}
for j in range(4,9):
    F=S.Poly(sum(S.rf(-4,k)*S.rf(j+3,k)/(S.rf(2,k)*S.factorial(k))*x**k for k in range(5)),x).monic().as_expr()
    assert S.expand(F-sum(S.Rational(c,table[j][-1])*x**k for k,c in enumerate(table[j])))==0
    assert F.subs(x,0)!=0 and F.subs(x,1)!=0
    if mode=="standard":
        mom=lambda k:S.rf(2,k)/S.rf(j,k)
        assert all(S.cancel(sum(c*mom(k+l) for (k,),c in S.Poly(F,x).terms()))==0 for l in range(4))
    else:
        assert all(S.integrate(x**(l+1)*(1-x)**(j-3)*F,(x,0,1))==0 for l in range(4))
print("five fixed quartics: all four positive-measure orthogonality conditions and nonzero endpoints verified")
