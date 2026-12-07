"""Rational proof of the early primitive and two numerical-node ratio obstructions."""
import sympy as s
X,Y,t,r=s.symbols("X Y t r")
P=1-3*X/t+(4/t-2)*X**2
W=X*(X-1)*(X-t)*P
B=(X-t)*X*(X-1)*(X-s.Rational(1,2))
H=s.integrate(B,X)
I=lambda f:s.integrate(f,(X,0,Y))
IW=I(W);IH=I(H)
assert s.factor(IW.subs(Y,1)-(2*t-1)**2/(60*t))==0
assert s.factor(IW.subs(Y,t)-t**3*(2*t-1)*(2*t**2-6*t+5)/60)==0
assert s.factor(IW.subs(t,s.Rational(1,2))-Y**2*(Y-1)**2*(Y-s.Rational(1,2))**2)==0
assert s.factor(H.subs(X,1)+s.Rational(1,120))==0
assert s.factor(H.subs(X,t)+t**3*(6*t**2-15*t+10)/120)==0
for f in (2*t**2-6*t+5,6*t**2-15*t+10):
    assert s.discriminant(f,t)<0 and s.LC(s.Poly(f,t))>0
a=6*Y**2-15*Y+10;b=4*Y**2-9*Y+5
q=s.Poly(48*Y**5-324*Y**4+890*Y**3-1245*Y**2+880*Y-250,Y,domain=s.QQ)
assert s.cancel(IH-Y**3*(Y*b-a*t)/120)==0
den=s.factor(s.cancel(IW.subs(t,Y*b/a)/q.as_expr()))
num,d0=den.as_numer_denom()
assert s.cancel(den+Y**3*(2*Y**2-6*Y+5)/(60*a*b))==0
assert num!=0 and s.gcd(q.as_expr(),d0)==1
D=(X-1)*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)
R=s.Poly(s.resultant(D,D.subs(X,r*X),X),r,domain=s.QQ).sqf_part()
R=R.exquo(s.Poly(r-1,r,domain=s.QQ))
assert R.degree()==30 and R.eval(1)!=0
for n,d in [(Y,1),(a,b)]:
    n,d=[s.Poly(f,Y,domain=s.QQ) for f in (n,d)]
    assert d.gcd(q).degree()==0
    h=sum([((n**i).rem(q)*(d**(R.degree()-i)).rem(q)*c).rem(q)
           for (i,),c in R.terms()],s.Poly(0,Y,domain=s.QQ)).rem(q)
    assert h.gcd(q).degree()==0
print("The first two clean W-primitive values are nonzero for every admissible real t; t=1/2 is independently excluded by a perfect-square primitive.")
print("All 30 ratios of different positive fixed nodes are accounted for over Q; both q(Y)=0 ratio gcds (Y and Y/t) are one, with no lost denominator.")
print("The complete six-dirty locus is empty; more than one dirty numerical abscissa forces exactly five in this original-stage chart. Unrestricted ERK12 remains 19–20.")
