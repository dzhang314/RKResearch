"""Exact scalar bridges for the localized pure-mask transfer."""
import sympy as S
b0,b1,b2,g0,g1,g2,h0,h1,h2,k,x,y,D,theta=S.symbols(
    "b0 b1 b2 g0 g1 g2 h0 h1 h2 k x y D theta")
bprime=[b-g/k for b,g in zip([b0,b1,b2],[g0,g1,g2])]
assert S.cancel(bprime[0].subs(g0,k*b0))==0
assert S.cancel(bprime[1].subs(g1,-g0).subs(g0,k*b0)-(b0+b1))==0
assert S.cancel(sum(bprime)-sum([b0,b1,b2])+(g0+g1+g2)/k)==0
assert S.cancel(sum(b*h for b,h in zip(bprime,[h0,h1,h2]))
    -sum(b*h for b,h in zip([b0,b1,b2],[h0,h1,h2]))
    +(g0*h0+g1*h1+g2*h2)/k)==0
assert S.expand((g1*(h1-h2)-g0*h2)
    -(g1*h1+g2*h2-(g0+g1+g2)*h2))==0
assert S.expand((g2*(h2-h1)-g0*h1)
    -(g1*h1+g2*h2-(g0+g1+g2)*h1))==0
assert S.expand((y-x/2)*(g1-x**3*b1/6)
    -((x+y)*g1+b1*x**3*(x-2*y)/12-3*x*g1/2))==0
t=S.symbols('t')
q=t*(t-x)*(t-y)
I=lambda f:S.integrate(f,t)
assert S.cancel(I(t*q).subs({y:x/2,t:x})+x**5/120)==0
print("local-axis live entries, two-pure relocation, grouped mask and early literal departure verified")
