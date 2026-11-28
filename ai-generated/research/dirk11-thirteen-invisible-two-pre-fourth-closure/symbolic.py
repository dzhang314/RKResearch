"""Two-variable exact polynomial projection after the literal first reverse clock."""
import sympy as S
X,p,s2,s0=S.symbols('X p s2 s0')
Q=q=72*p**3+(156-72*s2)*p*p+(80-150*s2-78*s0)*p-75*s2-90*s0
L=1+s2-p;D=S.Rational(4,3)*p+1-s2/4;M=(1+p)*L-D
U=-S.Rational(5,6)-p
assert S.expand(Q-72*(M*U-(L/4+D)*s0))==0
H=(X-1)*(X*X+(s2+1)*X-s0)
V=X*X+p*X+U
B=-D*X-M
I=X**4/20+p*X**3/12+U*X*X/6
cols=[S.Poly(S.rem(a,H,X),X) for a in [B*V,X*B*V,I]]
E=S.Poly(S.Matrix([[c.nth(i) for c in cols] for i in range(3)]).det(method='domain-ge'),p,s2,s0,domain=S.QQ)
print('marked determinant factors',[(f.total_degree(),f.degree(p),m) for f,m in E.factor_list()[1]],flush=True)
R=S.Poly(S.resultant(E.as_expr(),Q,p),s2,s0,domain=S.QQ)
fs=R.factor_list()[1]
print('resultant total degree/bidegree',R.total_degree(),R.degree(s2),R.degree(s0),flush=True)
for f,m in fs:
    print('factor',f.total_degree(),m,'terms',len(f.terms()),str(f.as_expr())[:240],flush=True)

quartic=-18*s0**4+69*s0**3*s2+612*s0**3+27*s0**2*s2**2-466*s0**2*s2-504*s0**2
quartic+=-45*s0*s2**3+52*s0*s2**2+298*s0*s2+216*s0+15*s2**4+50*s2**3+55*s2**2+20*s2
known=S.Poly(s0**4*(-6*s0+6*s2+11)**2*(13*s2+28)**2*quartic,s2,s0,domain=S.QQ)
assert R.monic()==known.monic()
print('exact resultant rational scale',R.LC()/known.LC(),flush=True)
