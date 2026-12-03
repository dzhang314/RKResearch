"""Direct exact secant and true normalized three-column factor."""
from sympy import Matrix, Rational as Q, cancel, factor, symbols
a,b,t,u,v,e=symbols("a b t u v e")
g=lambda s:-s/3-a*s/(6*(a+b*s))
d=cancel((g(v)-g(u))/(v-u))
assert cancel(d+Q(1,3)+a*a/(6*(a+b*u)*(a+b*v)))==0
L=g(u)+d*(t-u)
P=a*t/2+b*t*t/3+(a+b*t)*L
rhs=b*a*a*t*(t-u)*(t-v)/(6*(a+b*u)*(a+b*v))
assert cancel(-t*P-rhs)==0
mat=Matrix([[t,u,v],[t*t,u*u,v*v],[e,u*(a+b*u),v*(a+b*v)]])
assert factor(mat.det()-u*v*(v-u)*(e-t*(a+b*t)))==0
assert cancel(L.subs(a,0)+t/3)==0
assert cancel(L.subs(b,0)+t/2)==0
print("actual reverse secant and induced pivot factor; quadratic in the linear-component coefficient a")
print("both zero-coefficient limits propagate the literal degree-one/two normalized response")
