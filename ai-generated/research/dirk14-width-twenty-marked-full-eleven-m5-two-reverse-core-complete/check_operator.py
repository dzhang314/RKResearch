from sympy import Rational as Q, expand, symbols

x, e, u, y = symbols("x e u y")
a, b = -Q(1, 18), e/18
l, m = (5-30*a)/6, -2*b
L, S = l*x+m, a*x*x+b*x
assert expand(L.subs(x,e)-e) == 0 and expand(S.subs(x,e)) == 0
V = L*u+S*y
Tu = x*u-V
det = (1+a)*(2-l)+a*l
assert det == Q(7, 9)
qu = (e*e-10*e*x+30*x*x)/21
qy = -x*(x-e)*(6*x-e)/42
D = qu*u+qy*y
G = ((x+m)*Tu+a*D+b*V)/(2-l)
assert expand((1+a)*D+l*G-(x-b)*V+m*Tu) == 0
assert expand((2-l)*G-a*D-(x+m)*Tu-b*V) == 0
assert expand((L-e)*(qy-e*S)-(qu-e*L)*S+5*x*(x-e)**3/63) == 0
assert expand(L.subs(x,0)-e+10*e/9) == 0
print("Exact implicit-fourth paired-clock elimination and determinant verified.")
