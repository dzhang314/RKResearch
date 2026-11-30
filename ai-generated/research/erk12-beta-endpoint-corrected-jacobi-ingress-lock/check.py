"""The two exact real chronological quotient conditions at a Jacobi shadow."""
import sympy as S
X,x,y,d,u,e=S.symbols('X x y d u e')
R=(X-x)*(X-y)*(X-d);B=X*R
point_sum=x+y+d;pair_sum=x*y+x*d+y*d
F=lambda f:S.integrate(f,(X,0,X))
P=[S.div(S.cancel(F(v)/X),R,X)[0]for v in (B,X*B)]
assert S.expand(P[0]-(X/5-point_sum/20))==0
assert S.expand(P[1]-(X**2/6-point_sum*X/30+pair_sum/12-point_sum**2/30))==0
assert S.expand(P[1].subs(X,point_sum/4)-(pair_sum/12-point_sum**2/32))==0
assert S.expand(point_sum**2-3*pair_sum-((x-y)**2+(x-d)**2+(y-d)**2)/2)==0
assert S.factor(F(e*X*(1-e*X)).subs(X,1)) == -e*(2*e-3)/6
print('Exact divided quotients, real sum-of-squares contradiction, and the exceptional old moment e=3/2.')
