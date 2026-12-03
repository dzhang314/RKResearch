"""Exact fourth bush compatibility from the original quartic reverse band."""
from sympy import Poly, Rational as Q, div, factor, invert, rem, symbols
X,h,p,t=symbols("X h p t")
T=1-X;P2=X*X-X+p;Q3=(X-Q(1,2))*(X*X-X+Q(3,11)-p)
PP=66*p*p-18*p+1
HP=66*h**4-132*h**3+84*h*h-18*h+1
def J(f):
    return sum(c*X**(i+1)/(i+1)for (i,),c in Poly(f,X).terms())
def I(f):return J(f).subs(X,1)
E=T*Q3
P,r=div(I(E)-J(E),T,X)
assert r==0
Z=(352*p*X**2+25*X**2-506*p*X-5*X+55*p+7)/2640
assert factor(rem(P,Q3,X)-Z)==0
assert Poly(352*p+25,p).gcd(Poly(PP,p)).degree()==0
print("original reverse integral divided by T; its exact nonzero quadratic remainder Z")
K=X*P2*(X-h)*(X*X-Q(2,3)*X+p/3)
F=(11*p-2)/3326400
assert rem(I(T*K*Z)-F,PP,p)==0
assert Poly(F,p).gcd(Poly(PP,p)).degree()==0
print("regular actual old quartic, every h including double-pull: fourth bush of Z = (11p-2)/3326400")
Q0=X**4-2*X**2*(2*h*h-4*h+3)/3+X*(1-h)-(132*h**3-246*h*h+114*h+1)/198
Q1=X**3+4*X**2*(h-2)/5-3*X*(h-1)*(h+1)/5-2*h*(h-1)**2/5
K=X*(X-h)*(Q0+t*Q1)
B=rem(I(T*K*Z.subs(p,h-h*h)),HP,h)
B0=(1980*h**3*t+3300*h**3-2805*h*h*t-4840*h*h+1134*h*t+2055*h-123*t-235)/49896000
assert factor(B-B0)==0
t0=-(2772*h**3-4356*h*h-4189*h+9149)/3963
N=(540793*h**3-480315*h*h+35746*h+10310)/65912616000
assert rem(B.subs(t,t0)-N,HP,h)==0
assert Poly(N,h).gcd(Poly(HP,h)).degree()==0
print("singular physical y-last quartic: original fourth bush of Z coprime to all four h fibres")
slope=Poly(B,t).coeff_monomial(t)
assert Poly(slope,h).gcd(Poly(HP,h)).degree()==0
td=10*(263043*h**3-507375*h*h+381015*h-367280)/1657083
assert rem(B.subs(t,td),HP,h)==0
assert rem(-B.subs(t,0)*invert(slope,HP,h)-td,HP,h)==0
print("singular earlier-contact necessary t_dagger from the guarded original affine slope")
