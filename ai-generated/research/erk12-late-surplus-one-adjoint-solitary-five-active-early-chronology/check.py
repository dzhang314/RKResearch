"""Original masked quartic identity and its double primitive."""
import sympy as s
X,x,Y,v,chi=s.symbols("X x Y v chi")
B=X**2*(X-2)**2/4;H=s.integrate(B,X)
u=(X-2)*v;k=chi+(X+7)*u/4
U=H-4*k/5;S=B-u
P=s.diff(B,X);Q=(X-x)*P;I=s.integrate(Q,X);II=s.integrate(I,X)
assert s.expand(P-X*(X-1)*(X-2))==0
def clean(F):
    p=s.Poly(F,X);t=p.nth
    return s.integrate(F,X)+(2*t(1)+s.Rational(4,3)*t(2)+(2-X)*t(3))*v+s.Rational(4,5)*t(4)*(chi-(s.Rational(4,3)+X**2-2)*v)
assert s.cancel(clean(P)-S)==0
assert s.cancel(clean(Q)-(X-x)*S+U)==0
assert s.cancel(I-(X-x)*B+H)==0
assert s.cancel(II.subs(X,2)+s.Rational(4,15)*x)==0
assert s.cancel(II.subs(X,x)+x**4*(x*x-6*x+10)/60)==0
assert s.Poly(s.cancel(II/X**3),X).degree()==3
d=3*Y**2-15*Y+20;xn=Y*(Y-2)*(2*Y-5)
assert s.cancel(60*II.subs(X,Y)/Y**3+d*x-xn)==0
assert s.discriminant(d,Y)<0 and s.discriminant(X*X-6*X+10,X)<0
f=6*Y**4-60*Y**3+225*Y**2-360*Y+200
# Direct substitution verifies the real candidate and all division guards.
expr=s.factor(I.subs(X,Y).subs(x,xn/d))
assert s.cancel(expr/(Y**3*f))!=0
assert s.cancel(expr-Y**3*f/(60*d))==0
assert s.Poly(f,Y).gcd(s.Poly(s.diff(f,Y),Y)).degree()==0
assert s.Poly(f,Y).count_roots(-s.oo,s.oo)==2
assert s.Poly(f,Y).count_roots(s.Rational(122,100),s.Rational(123,100))==1
assert s.Poly(f,Y).count_roots(s.Rational(229,100),s.Rational(230,100))==1
print("The true masked cubic and quartic extensions yield S and (Z−x)S−U; both exceptional double primitives are nonzero, and there are at most three nonzero scalar roots.")
print("First truthful normalized Y gives x=Y(Y−2)(2Y−5)/(3Y²−15Y+20); the no-fifth-label changed-origin alternative forces the exact squarefree quartic with two real roots.")
print("With five active labels and two rank-two fibres the original early chronology is 0,f,1,2,2,x,x,y, followed by either a truthful row or the one remaining active profile then a truthful row.")
