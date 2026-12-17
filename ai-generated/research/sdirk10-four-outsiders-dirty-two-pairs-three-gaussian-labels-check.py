from sympy import Poly, QQ, cancel, fraction, integrate, symbols

u,t,x = symbols("u t x")
Q = Poly(8*u**4-80*u**3+20*u*u+60*u+15,u,domain=QQ)
k = lambda a: 1+2*a-a*a
H = lambda a: -2+a+4*a*a-a**3
D = lambda a: 4*a**3-12*a*a+3*a+2
G = lambda a: -k(a)*D(a)/(2*H(a))

def remainder(a):
    n,d = map(lambda b: Poly(b,u,domain=QQ), fraction(cancel(a)))
    assert Q.gcd(d).degree()==0
    return n.rem(Q).primitive()[1].clear_denoms()[1].as_expr()

g=G(u)
A=[remainder(f) for f in (2*g-1,4*g*G(u/2)-k(u),2*g*k(2*u)-1,4*g*g-1)]
assert A==[-428*u**3+152*u**2+331*u+75,
           64750656*u**3-22099413*u**2-51581377*u-12570255,
           35543*u**3-12132*u**2-28312*u-6900,
           313019032*u**3-106836034*u**2-249351224*u-60765045]
M=H(u)*(2*x-1-x*x/2)+(3*u-2)*(x-1)*(x-1-u)
M=integrate(M,x)-M
R=[remainder(Poly(F.subs(x,1+2*u-2*t),t).rem(Poly(D(t),t)).nth(2))
   for F in (M,integrate(M,x)-M)]
assert R==[32*u**3+72*u**2-124*u+1,281*u**3-364*u**2+82*u-49]
assert all(Q.gcd(Poly(a,u,domain=QQ)).degree()==0 for a in A+R)
print("Four outsiders: the three-dirty-Gaussian 2+2 case has 4+2 nonzero exact cuts")
