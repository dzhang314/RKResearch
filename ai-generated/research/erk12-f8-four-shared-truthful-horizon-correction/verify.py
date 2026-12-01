"""Original pure-cubic branch with the actual normalized primal horizon retained."""
import sympy as S
Y,t,r,v,B,h=S.symbols("Y t r rho old_rt tau")
Q=S.Rational
P=Y*(Y-1)*(Y-t)*(Y-r)
eq=lambda f,g=0:S.cancel(f-g)==0
I=lambda f,x:sum(c*x**(j+1)/(j+1) for (j,),c in S.Poly(f,Y).terms())
b0=t*t*(3-2*t); b1=t*t*(t-1)
mt=-t*t*(t-1)**2/4
assert eq(b0/2+b1,t*t/2) and eq(b0/3+b1,t**3/3)
assert eq(b0/4+b1-t**4/4,mt)
b=(h-r)/(t-r);c=(t-h)/(v*(t-r))
assert eq(b+c*v,1) and eq(t*b+r*c*v,h)
assert eq((1-t/h)*b+(1-r/h)*c*v)
a=b*t*t*(2*t-3)+c*r*r*(2*r-3)-6*c*t*(t-1)*B
f=S.cancel(P/(Y-t))/S.diff(P,Y).subs(Y,t)+v*S.cancel(P/(Y-r))/S.diff(P,Y).subs(Y,r)
assert eq(f.subs(Y,0)) and eq(f.subs(Y,1)) and eq(f.subs(Y,t),1) and eq(f.subs(Y,r),v)
A=lambda q:S.cancel(a*I(q,1)+b*I(q,t)+c*I(q,r)+mt*S.Poly(q,Y).nth(3))
K=r*r*(r-1)**2-v*t*t*(t-1)**2
orig=4*t*(t-1)*(t-Q(1,2))*B-K
F=A(f)
num,den=F.as_numer_denom()
assert eq(den,4*r*v*t*(r-1)*(r-t)**2*(t-1))
assert eq(S.resultant(num,orig,B),4*r*t*(t-h)*(r-1)*(r-t)*(t-1)*K)
print("actual mixed leaf retains tau=1/p; corrected exact resultant still forces K=0 when t is not the physical endpoint")
v0=r*r*(r-1)**2/(t*t*(t-1)**2)
assert eq(F.subs(v,v0).subs(t,Q(1,2)),B*(2*h-1)/(16*r*r*(r-1)**2*(2*r-1)))
assert eq(A(P).subs({v:v0,B:0}),t*t*(h+2)*(t-1)**2/5)
print("singular t=1/2 still forces the literal tap zero; corrected quartic residual is (tau+2)*t²*(t-1)²/5")
assert all(eq(A(Y**j*(Y-1)).subs({v:v0,B:0,h:-2}))for j in range(1,4))
print("at tau=-2 the entire actual enlarged {f(1)=0} ambient space pays this high functional; exterior exception is real at the reduced gate")
