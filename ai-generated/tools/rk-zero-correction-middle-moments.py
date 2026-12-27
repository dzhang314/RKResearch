"""Exact finite moment candidates for the zero-correction repeat shape."""
import sympy as S
from sympy.polys.matrices import DomainMatrix
X,x,t=S.symbols('X x t')
F=S.Poly((X-x)*X**2*(60*x**3-60*(3+t)*x**2*X+15*(3+t)*(4+t)*x*X**2-(3+t)*(4+t)*(5+t)*X**3),X)
J=lambda f:S.Poly(sum(c*X**(k[0]+1)/S.Integer(k[0]+1) for k,c in f.terms()),X)
F1=J(F);F2=J(F1)
tests=[F,F*S.Poly(X,X),F*S.Poly(X**2,X),F1,F1*S.Poly(X,X),F2]
def mom(f,j):return S.expand(sum(c/S.Integer((k[0]+j+1)*(k[0]+j+2)) for k,c in f.terms()))
M=S.Matrix([[mom(f,j) for j in range(5)] for f in tests])
minors=[DomainMatrix.from_Matrix(M[[j for j in range(6) if j!=i],:]).to_field().det().as_expr()
        for i in range(6)]
common=S.gcd_list(minors)
assert S.expand(common-x**6*(t+3))==0
ps=[S.Poly(S.cancel(p/common),t,x).clear_denoms()[1].primitive()[1].as_expr() for p in minors]
print('degrees',[(S.degree(p,t),S.degree(p,x)) for p in ps],flush=True)
g=None
for i in (2,4,5):
 r=S.resultant(ps[0],ps[i],t)
 assert r
 p=S.Poly(r,x).primitive()[1]
 g=p if g is None else S.gcd(g,p)
 print('resultant',i,'degree',p.degree(),'gcd degree',g.degree(),flush=True)
factors=S.factor_list(g.as_expr(),x)[1]
assert [(S.degree(f,x),k) for f,k in factors]==[(1,15),(1,65),(10,1),(10,2)] or sorted((S.degree(f,x),k) for f,k in factors)==[(1,15),(1,65),(10,1),(10,2)]
field_gcds=[]
for fac,mul in factors:
 if fac==x:continue
 d=S.degree(fac,x)
 if d==1:
  rt=S.solve(fac,x)[0]
  gg=S.gcd_list([p.subs(x,rt) for p in ps])
  assert rt==1 and S.expand(gg-S.prod(t-j for j in range(5,10)))==0
  print('linear',rt,S.factor(gg),flush=True);continue
 rt=S.CRootOf(fac,0)
 K=S.QQ.algebraic_field(rt)
 gg=None
 for p in ps:
  co=S.Poly(p,t).all_coeffs()
  coeff=[K.new([S.QQ.convert(q) for q in S.Poly(S.rem(c,fac,x),x).all_coeffs()]) for c in co]
  poly=S.Poly.from_list(coeff,gens=t,domain=K)
  gg=poly if gg is None else S.gcd(gg,poly)
  if gg.degree()==0:break
 field_gcds.append(gg.as_expr())
 print('field',d,'gcd degree',gg.degree(),'polynomial',gg.as_expr(),flush=True)
assert set(field_gcds)=={t,t-4}
print('Only x=1 and t=5,6,7,8,9 survive the scalar moment test.')

# Every surviving scalar moment kernel consists of just one
# reflected monomial, which the actual matched contact forbids.
for tau in range(5,10):
 mat=M.subs({x:1,t:tau})
 ker=mat.nullspace()
 assert len(ker)==1
 H=S.Poly((1-X)*sum(ker[0][j]*X**j for j in range(5)),X).monic()
 assert S.expand(H.as_expr()-(X-1)**(tau-4))==0
 print('matched-contact exclusion',tau,H.as_expr(),flush=True)
