"""Exact polynomial audit of the rank-(5,7) second-departure obstruction."""
from math import factorial
import sympy as s

x,r,e=s.symbols("x r e")
q=s.Rational
a=q(90,181)
K=x*(x-q(1,2))*(x-1)
Q=(x-q(1,3))*(x-q(2,3))
P=-30+(586*x-1220*x**2+815*x**3)/3
V=K*Q
H=K+27*(x-q(1,2))*(x-1)*e
S=H-18*V
U=H-q(9,2)*V
W=(x-a)*S
exception=55*r**3-66*r**2+30*r-5

def same(f,g):
    assert s.expand(f-g)==0, (f,g)
def congruent(f,g):
    assert s.rem(s.expand(f-g),exception,r)==0, (f,g)

T_S=-q(3,4)*(x-1)*(2*x-1)**2*(x**3-x**2-6*e)
same(T_S,(2*x-1)*U/3)
same(U.subs(e,0),-q(9,4)*x**2*(x-1)**2*(2*x-1))
same(U.subs(e,P),q(9,4)*(x-1)*(2*x-1)*(3*x-2)*(3*x-1)*(181*x-90))
for label,sites in ((0,[0,q(1,2),1]),(P,[1,q(1,2),q(1,3),q(2,3),a])):
    for site in sites:
        assert W.subs(e,label).subs(x,site)==0
assert U.subs(x,1)==W.subs(x,1)==0
same((W*x*(x-1)-q(2,3)*(x-a)*(6*x**2-6*x+1)*U).subs(e,0),0)
same((W-2*(271*x-135)*U/543).subs(e,P),0)
print("Actual low-grade support implication and both label ratios verified")

def scaled_moment(f,k):
    """r^degree * integral f(t/r) (1-t)^k dt, with nominal e=0."""
    p=s.Poly(f.subs(e,0),x)
    return s.expand(sum(v*r**(p.degree()-n)*
        q(factorial(n)*factorial(k),factorial(n+k+1)) for (n,),v in p.terms()))

D=scaled_moment(U,5)
L=scaled_moment(x*U,5)
M=scaled_moment(W,5)
same(scaled_moment(U,6),exception/6160)
# L = r^6 * moment(xU); D = r^5 * moment(U).
congruent(L,D)
same(D,(33*r**3-44*r**2+22*r-4)/2464)
same(M,(59400*r**5-163515*r**4+218295*r**3-
        162932*r**2+65100*r-10860)/3344880)
congruent(r*D,-(32*r**2-35*r+10)/61600)
assert s.discriminant(32*r**2-35*r+10,r)==-55

xm=(55*r**2-66*r+30)/5
ratio=2*(11385*r**2-11872*r+5113)/543
congruent(r*xm,1)
congruent(M,r*D*ratio)
print("Exceptional moment ratios: x =",s.factor(xm),"W/U =",s.factor(ratio))

dirty=21010*r**2-20737*r+9055
clean=79860*r**2-63932*r+13355
congruent(ratio-2*(271*xm-135)/543,4*dirty/2715)
congruent(ratio*xm*(xm-1)-q(2,3)*(xm-a)*(6*xm**2-6*xm+1),-14*clean/13575)
assert s.discriminant(dirty,r)==-330959031
assert s.discriminant(clean,r)==-178820576
print("Both grade-six labels ruled out at physical stage 14 by negative discriminants")
