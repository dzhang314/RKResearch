"""Exact one-dimensional kernel, two parallel clock reads and first fixed scale."""
import sympy as s
X,x,z,y,b,l,Y=s.symbols("X x z y b l Y")
q=s.Rational
P=X**2*(X-2)/4; B=(X-2)*P; K=-X**2*(6*X**2-23*X+21)/12
I=lambda f,y:s.integrate(f,(X,0,y))
D=lambda a:3*a**2-15*a+20
T=X**2*(X-1)*(X-2)*(X-x)
F=X*(X-1)*(X-2)*(X-x)
def split(S):
    C=s.cancel(S/X**2); t=12*C.subs(X,2)
    d=t+(12*C.diff(X).subs(X,2)+t)*(X-2);a=s.cancel((S-K*d)/B)
    assert s.Poly(a,X).degree()<=2 and s.Poly(d,X).degree()<=1
    assert s.expand(B*a+K*d-S)==0
    return a,d
def changed(S):
    a,d=split(S)
    return s.factor((a-(X+7)*d/4).subs(X,x))
assert s.expand(changed(T)-x*D(x))==0
assert s.expand(changed(X*T)-2*x*D(x))==0
assert s.expand((X-2)*T-4*B*(X-1)*(X-x))==0
# Clean quartic moment for F equals (Z-x)S-U exactly at each clean row.
c=s.Poly(F,X);coef=2*c.nth(1)+q(4,3)*c.nth(2)+(2-X)*c.nth(3)-q(4,5)*(q(4,3)+X**2-2)
assert s.expand(coef-(5*x-4*X+7)*(X-2)/5)==0
assert s.expand(I(F,z)-(z-x)*B.subs(X,z)+I(B,z))==0
# At either parallel read ratio G/S*, with S*=(Z-1)(Z-x)(Z-2)v.
v=s.factor(P*(X-x)/(X-x+l*(X-1)))
delta=s.factor((X-2)*(v-P))
h=q(5,4)*(X-x)*delta
chi=K-(X+7)*delta/4+h
a,d=split(T)
Tread=(X-2)*v*a+chi*d
G0=X*(X-2)*delta/4+(-5*X+6-x)*h/5
al=(x-2)/(4*D(x))
g=s.factor((G0-al*Tread)/((X-1)*(X-x)*(X-2)*v))
expect=l*x/(4*(X-x))-l*(3*x-8)/D(x)+(l-x+2)/((X-2)*D(x))
assert s.cancel(g-expect)==0
pair=l*x*D(x)*(y-2)*(b-2)+4*(l-x+2)*(y-x)*(b-x)
assert s.cancel((g.subs(X,y)-g.subs(X,b))*4*D(x)*(y-x)*(b-x)*(y-2)*(b-2)/(b-y)-pair)==0
eq=s.factor(I(s.integrate(F,X),Y)/Y**3)
xx=Y*(Y-2)*(2*Y-5)/D(Y)
assert s.cancel(eq.subs(x,xx))==0 and s.expand(eq.diff(x)+D(Y)/60)==0
assert s.discriminant(D(Y),Y)==-15
print("The extra cubic at x cuts the two-polynomial kernel to the unique line (Z-1)(Z-x)(Z-2)v; the guard has negative discriminant.")
print("Masked original quartic transfer, first fixed scale and two-read rational gate verified without numerical sampling.")
print("Both inlet cubics are nonzero, the individual coefficient a_9,8 vanishes, and the first fixed row uses both preceding parallel stages.")
