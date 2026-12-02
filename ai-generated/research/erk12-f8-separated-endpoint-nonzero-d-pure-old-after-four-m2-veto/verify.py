"""Exact actual cubic and quartic residue checks for the nonzero-d m=2 prefix."""
from sympy import QQ, Poly, factor
from sympy.polys.fields import field

F,s,t,w,x,y=field('s t w x y',QQ)
o=F(1)
sig1=s+t+w+x
sig2=s*t+s*w+s*x+t*w+t*x+w*x
sig3=s*t*w+s*t*x+s*w*x+t*w*x
sig4=s*t*w*x
q=lambda y:y*y-sig1*y+sig2
D=(y-s)*(y-t)*(y-w)
assert (y*y*q(y)-sig3*y+sig4)==D*(y-x)
z=Poly(D.numer.as_expr(),y.as_expr())
assert factor(Poly((y*q(y)).numer.as_expr(),y.as_expr()).rem(z).nth(2)+x.as_expr())==0
kap=s/q(s)
dd=-kap*(sig3-sig4)/2;gt=kap*q(t)/t
def cubic(d,g):
    a=s*s/2+d
    f=-a*(t-1)/(2*(s-1))
    e=2*d/3+(a-s**3/3-2*d/3)*(t-1)/(s-1)
    B=(d/s+o/2)/(s-1);A=-o/2-B
    return g*(A*t*t/2+B*t**3/3)-(f-A*d-B*e)
assert cubic(dd,gt)==-s*t*w*w*x*x*(s-t)*(t-1)/(4*q(s)**2)
assert cubic(-s**3/2,s**3/t**3)==-s**3*(s-t)*(t-1)/(4*t)
# The pure cubic-old probe on the rank-deficient true inverse-cube donors.
Z=lambda u:u*(u-s)*(u-t)*(u-w)/((1-s)*(1-t)*(1-w))
assert Z(o)==1 and all(Z(a)==0 for a in (F(0),s,t,w))
print('Exact nonzero-y residue coefficients, full-rank quartet δ condition, and both original cubic residuals')
print('Rank-drop cubic pure-old detector is the actual degree-four cardinal with nonzero first coefficient')
