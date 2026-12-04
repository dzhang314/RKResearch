from sympy import Rational as Q, cancel, diff, symbols

x, a, b, l, B, g = symbols("x a b l B g")
S1 = x**2*(3-x)*B/3 + 8*g/3
S2 = x**2*(2*x-3)*B/12 - g/3
assert cancel(S1+2*S2-x**2*B/2-2*g) == 0
assert cancel(S1+4*S2-x**3*B/3-4*g/3) == 0
assert cancel((S1+16*S2).subs(x,2) - (20*B-8*g)/3) == 0
assert cancel((20*B-8*g)/3 - 32*B/5 - (-Q(8,3)+4*l/15)*g
              - Q(4,15)*(B-l*g)) == 0
n = S2 - l*((1-x)*g+S1/4)
closed = x**2*((2+l)*x-3*(1+l))*B/12 + (l*x-(1+5*l)/3)*g
assert cancel(n-closed) == 0
assert cancel(n.subs(x,2)-(1-l)*(B-g)/3) == 0
D2 = -(1-l)**2/3
rho = (1-l)/3
assert cancel(D2*g+rho*(B-l*g)-n.subs(x,2)) == 0
gamma = x**2*(x-2)/4
D = l*x+(1-4*l)/3+(1-l)/(3*(x-2))
assert cancel(n.subs(g,gamma*B)/(gamma*B)-D) == 0
assert cancel(D.subs(x,1)) == 0
J = -(1-l)/3
local_slope = D2-2*l-(1-4*l)/3
assert cancel(local_slope+(2+l**2)/3) == 0
law = 1/(a-2)+1/(b-2)-2
factored_slope = J*(1+1/(2-a)+1/(2-b))
assert cancel((factored_slope - (1-l**2)/3).subs(l,law)) == 0
assert cancel((local_slope-factored_slope).subs(l,law)) == -1
assert cancel(local_slope.subs(l,1)) == -1
assert J.subs(l,1) == 0
print("doubled-local interpolation slopes: -(2+lambda^2)/3 and (1-lambda^2)/3")
print("constant obstruction: -1, including lambda=1")
print("surviving numerical ranks E6..E10:", [14, 16, 17, 18, 19])
