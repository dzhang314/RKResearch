"""Exact neutral intercept and elementary primitive identities."""
from fractions import Fraction as F
from sys import argv
assert argv[1:] in ([],["direct"])
z=F(1)
M=F(3,10)*z*z
S=F(6,5)*z
D=9*M-2*S*S
assert D==-F(9,50)*z*z and M*S/(5*D)==-F(2,5)*z
# Compare the literal affine intercept to the already paid charged third
# over complete degree-bounded rational sample sets; no solution claim.
count=0
for a in (F(-3),F(-1),F(1,3),F(2),F(7)):
    for b in (F(-7),F(-2),F(1,2),F(3),F(5)):
        D=(2*b-a)*(2*a-b)
        C=a*a+b*b-4*a*b
        if not (D and C and (a+b)):continue
        z=-a*b*(a+b)/C
        if argv[1:]:
            ell0=a*b*(a+b)/(5*D)
            difference=ell0-z
        else:
            Ig=lambda x:x**5/5-(a+b)*x**4/4+a*b*x**3/3
            P=lambda x:x**4/4-(a+b)*x**3/3+a*b*x*x/2
            ell0=(b*Ig(a)/P(a)-a*Ig(b)/P(b))/(b-a)
            difference=ell0-z
        assert difference==-3*a*b*(a+b)*(3*a*a-7*a*b+3*b*b)/(5*D*C)
        for x in (F(-1),F(1,2),F(5)):
            i0=x**4/4-(a+b)*x**3/3+a*b*x*x/2
            ix=x**5/5-(a+b)*x**4/4+a*b*x**3/3
            i2=x**5/20-(a+b)*x**4/12+a*b*x**3/6
            assert i2==x*i0-ix
        count+=1
print("Exact neutral intercept, charged ratio and second primitive fixtures:",count)
