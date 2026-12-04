from sympy import Rational as Q, cancel, discriminant, symbols
x,a,b=symbols("x a b")
k=-Q(4,3)/((2-a)*(2-b))
q=cancel((k*(x-1)*(x-a)*(x-b)-4*(x/3-1))/(x-2))
assert q.as_poly(x).degree() <= 2
D=q+(x-1)*(x-2)
J=x**3/3-x**2
U=x**2*(x-2)**2/4
gam=x**2*(x-2)/4
E=J-(x-1)*U
assert cancel(E + x**3*(3*x**2-15*x+20)/12) == 0
assert discriminant(3*x**2-15*x+20,x) == -15
assert cancel(D.subs(x,0)-k*a*b/2) == 0
assert cancel(E+gam*D - x**2*k*(x-1)*(x-a)*(x-b)/4) == 0
ga=-E/D
V=U-(x-2)*ga
ma=V*(x-b)/(a-b); mb=V*(a-x)/(a-b)
assert cancel(ma+mb-V) == 0
assert cancel(a*ma+b*mb-x*V) == 0
assert all((5-r)+(2-(3-r))==4 for r in (1,2,3))
print("calibrating cubic coefficient: -4/[3*(2-a)*(2-b)]")
print("real nonzero-receiver guard quadratic discriminant: -15")
print("third new clock: two separate nonzero incoming fibres; at most 4 choices")
print("ordered extended inlet cap:",1240*4)
