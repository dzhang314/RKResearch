"""Exact two exceptional real terminal branches with all orientation denominators."""
from math import prod
from sympy import QQ, Poly, Rational, cancel, factor, fraction, gcd, groebner, symbols
from sympy.polys.fields import field
r,x,y=symbols("r x y")
J=lambda r:-1+20*r-120*r*r+300*r**3-330*r**4+132*r**5
I=lambda j:r**(j+2)/(j+2)-r**(j+1)/(j+1)
D=factor(I(1)*I(3)-I(2)**2)
S=factor((-I(2)*I(3)+I(1)*I(4))/D)
P=factor((I(2)*I(4)-I(3)**2)/D)
assert D==r**6*(3*r*r-12*r+10)/720
assert S==r*(4*r*r-15*r+12)/(3*r*r-12*r+10)
assert cancel(P-r*r*(6*r*r-20*r+15)/(5*(3*r*r-12*r+10)))==0
assert gcd(D,J(r))==1
assert cancel(I(3)-S*I(2)+P*I(1))==cancel(I(4)-S*I(3)+P*I(2))==0
K=lambda a,b:r**4/4-(a+b)*r**3/3+a*b*r*r/2
nu=(30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)
F=x**4*(y-1)*K(y,1)-y*y*(6*y*y-15*x*y+10*x*x)*(x-1)*K(x,1)+nu*(x-y)*K(x,y)
fr=QQ.frac_field(r)
G=Poly(F.subs(y,S-x),x,domain=fr).rem(Poly(x*x-S*x+P,x,domain=fr))
a,b=G.nth(0),G.nth(1)
for v in (S,P,a,b):assert gcd(fraction(cancel(v))[1],J(r))==1
num,den=fraction(factor(a*a+a*b*S+b*b*P))
assert gcd(num,J(r))==gcd(den,J(r))==1
print("All Jacobi roots: actual symmetric solve, remaining original primitive norm degrees",
      Poly(num,r).degree(),Poly(den,r).degree(),"and both gcds one")

L,x,y=field('x y',QQ); one=L(1)
xs=[x,y,one]
m=[one,y**3*(6*y*y-15*x*y+10*x*x)/x**5,
   (30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5]
w=[one/(a*prod((t-u for j,u in enumerate(xs)if i!=j),start=one))for i,(a,t)in enumerate(zip(m,xs))]
A=lambda j,v:v**(j+4)/(j+4)-(1+x+y)*v**(j+3)/(j+3)+(x+y+x*y)*v**(j+2)/(j+2)-x*y*v**(j+1)/(j+1)
L0,L1=[sum(v*A(k,t)for v,t in zip(w,xs)) for k in (1,2)]
B0=sum(v*t*J(t)for v,t in zip(w,xs))
E=[(L0/(x**3*(x-2))).numer.as_expr(),(L1/x**4).numer.as_expr(),(B0/x).numer.as_expr()]
x,y=x.as_expr(),y.as_expr()
G=groebner(E,x,y,order="lex")
p=y**3*(y-1)*(5*y-4)*(9*y*y-21*y+16)
q=y**2*(y-1)*(1240*x+1935*y**3-4143*y*y+2076*y)
assert G.contains(p) and G.contains(q)
assert 21*21-4*9*16==-135
assert factor(q.subs(y,Rational(4,5))+Rational(3968,25)*x)==0
print("Contact-functional zero: exact lex ideal contains",p)
print("Only real live projection y=4/5 gives excluded x=0")
