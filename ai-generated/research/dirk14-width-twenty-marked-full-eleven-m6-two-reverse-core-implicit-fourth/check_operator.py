from sympy import Rational as Q, cancel, expand, factor, symbols

x, a, b, u, y = symbols("x a b u y")
l, m = (5-30*a)/6, -2*b
L, S = l*x+m, a*x*x+b*x
V = L*u+S*y
Tu = x*u-V
det = (1+a)*(2-l)+a*l
assert expand(det-7*(6*a+1)/6) == 0
qu = (180*a*b*x-30*a*x*x+72*b*b-30*b*x+5*x*x)/(7*(6*a+1))
qy = 12*x*(x-3*b)*(a*x+b)/(7*(6*a+1))
D = qu*u+qy*y
G = ((x+m)*Tu+a*D+b*V)/(2-l)
assert cancel((1+a)*D+l*G-(x-b)*V+m*Tu) == 0
assert cancel((2-l)*G-a*D-(x+m)*Tu-b*V) == 0
e = -b/a
f = (e+2*b)/l
assert cancel(qu.subs(x,f)-e*e+b*b*(18*a+1)**2/(35*a*a*(6*a-1)*(6*a+1))) == 0
assert cancel((f-e).subs(a,-Q(1,18))) == 0
R = expand((x-b)*V-m*Tu-5*((x+m)*Tu+b*V))
assert expand(R.subs(a,-Q(1,6))-(36*b*b-30*b*x+5*x*x)*u+x*(x-6*b)*(x-3*b)*y) == 0
assert expand(L.subs({a:-Q(1,6),x:24*b/5})-6*b) == 0
assert expand((36*b*b-30*b*x+5*x*x).subs(x,24*b/5)-36*b*b/5) == 0
print("Exact three-commutator common-root exclusion, including singular determinant, verified.")
