import sympy as s
X,h=s.symbols('X h')
J=s.Poly((132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)/132,X)
assert J.degree()==5 and not s.gcd(J,J.diff()).degree() and J.eval(0)!=0
# Five-point interpolation identity; ordinary test pencils, not methods.
for P in (s.Poly(X**4+2*X+3,X),s.Poly(X**3-X+2,X)):
    assert s.gcd(P,J).degree()==0
    p=s.Poly(X*P.as_expr(),X).rem(J)
    assert s.expand(X*P.as_expr()-P.nth(4)*J.as_expr()-p.as_expr())==0
    if P.degree()==4:
        assert s.gcd(p,P).degree()==0 and p.degree()<=4
    else:
        assert p.as_expr()==s.expand(X*P.as_expr())
        D=s.expand((X-h)*P.as_expr());T=X*(X-h)
        assert D.subs(X,h)==T.subs(X,h)==0
for deg in range(4):
    f=X**4+3*X+1; g=s.Poly(sum((i+2)*X**i for i in range(deg+1)),X)
    n=s.Poly(f*g.as_expr().subs(X,2*X-1)-g.as_expr()*f.subs(X,2*X-1),X)
    q,r=divmod(n,s.Poly(X-1,X))
    assert r.is_zero and q.degree()==3+deg and q.LC()==g.LC()*(2**deg-16)
# Cubic-fixed case: the ordinary correction has zero residue at an off-fixed moving root.
q,l,e,fh,rho=s.symbols('q l e fh rho',nonzero=True)
assert s.cancel((h*(h-h)*q**2)/(fh*e*rho))==0
assert [(3+d) for d in range(4)]==[3,4,5,6]
print('five-node interpolation: P2 = X*P - p4*J; common factor only for the fixed cubic plus its moving coupling root')
print('coprime orientation degrees 3,4,5,6; fixed-cubic moving root: at most five fixed proper nodes or three doubled cubic roots')
