"""Check the exact sign polynomials for the two calibrated exits."""
from fractions import Fraction as F
# A dict maps exponents of the two seed clocks to exact coefficients.
def add(*ps):
    out={}
    for p in ps:
        for e,c in p.items(): out[e]=out.get(e,F(0))+c
    return {e:c for e,c in out.items() if c}
def mult(a,b):
    return add(*[{tuple(i+j for i,j in zip(e,f)):x*y}
                 for e,x in a.items() for f,y in b.items()])
def scale(a,s):
    return {e:c*s for e,c in a.items() if c*s}
a,b={(1,0):F(1)},{(0,1):F(1)}
aa,ab=mult(a,a),mult(a,b)
assert add(scale(aa,F(4,9)),scale(aa,-F(1,2)))==scale(aa,-F(1,18))
s=add(a,b)
disc=add(scale(mult(s,s),F(1,9)),scale(ab,-F(1,2)))
assert disc==scale(mult(add(scale(a,2),scale(b,-1)),add(a,scale(b,-2))),F(1,18))
# The double-root abscissa is 2(a+b)/3.
assert F(2,3)*(1+F(1,2))==1 and F(2,3)*(1+2)==2
print("One-label discriminant, two-label discriminant, and both double-root seed coincidences: exact.")
