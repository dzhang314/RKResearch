"""Direct actual first-twin obstruction and independent guarded solve."""
import sympy as S
Q=S.Rational
a,b,x,s,d,La,Lb=S.symbols("a b x s d La Lb")
da=-a*a/2;db=a*x-b*b/2
P=S.factor(S.Matrix([[a*(a-1),b*(b-1)],[(a-1)*da,(b-1)*db]]).det())
assert S.cancel(P-(a-1)*(b-1)*(a*db-b*da))==0
assert S.cancel(db.subs(x,b*(b-a)/(2*a))+a*b/2)==0
assert S.expand(2*(-a*(d+Q(1,2))/2-d*(1-a)/2))==-d-a/2
print("direct physical s=3/2 equal moments + d,Cd kill force a common -a*c/2 profile if either dirty tap is present; impossible")
Ja=x*da*(1-a)/(db*(b-a))
Ea=2*a/3
E=Ea+(1-a)*((a*a*x-b**3/3)/db-Ea)/(b-a)
M=S.Matrix([[a*a-E*a,b*b-E*b],[da-Ja*a,db-Ja*b]])
xc=s*b*(a-b)/(s*(a*a-2*a)+3*a*a)
R=(M.inv()*S.Matrix([Q(1,3)-E/2,-Ja/2])).applyfunc(S.factor)
d1=S.factor((a*R[0]+b*R[1]-Q(1,2)).subs(x,xc))
ref=-a*(2*s-3)*(b*s+3*b-2*s)/(2*(-3*a*b*s-9*a*b+2*a*s*s+6*a*s+2*b*s*s+6*b*s-6*s*s))
assert S.cancel(d1-ref)==0
assert S.factor(M.det().subs(x,xc).subs(s,Q(3,2)))==-2*a*b*(a-1)*(a-b)*(b-1)/((3*a-2)*(3*b-2))
assert S.cancel(db.subs(x,xc).subs(s,Q(3,2))-a*b*(2-3*b)/(2*(3*a-2)))==0
assert S.cancel(d1.subs(s,Q(3,2)))==0
print("guarded original p1 solve is nonsingular at the resonance and gives exact d_p1=0; a,b=2/3 excluded by actual clean p1 support")
