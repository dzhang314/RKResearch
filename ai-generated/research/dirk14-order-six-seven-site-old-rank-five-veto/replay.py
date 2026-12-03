import sympy as S

x,y,z=S.symbols("x y z")
Q=S.Rational
P=lambda t:16-120*t+240*t*t-140*t**3
U=lambda t:4*t*t*(1-t)*(7*t*t-8*t+2)
assert S.expand(S.diff(U(z),z)-z*P(z))==0
assert S.degree(S.gcd(P(z),U(z)),z)==0
assert S.degree(z*z*P(z)-5*U(z),z)==4
top=S.expand(z**3*(1-z)**3/3-(1-z)**2*z**4/4)
assert S.Poly(top,z).nth(6)==-Q(7,12)
assert S.integrate(top,(z,0,1))==0

mu=x**3/(6*P(x))
hx=x**3/6
hy=mu*P(y)
tap=(hy-y**3/6)/(x*(x-y))
diag=y/2-x*tap/y
f=S.cancel((tap*hx+diag*hy-hy*(5*x/6-y/3))/(x*x*(x-y)))
g=S.cancel(((x+y)*hy+y**3*(y-2*x)/12-hy*(3*x/2+(y-x)/(240*mu)))/(x-y))
F,G=S.fraction(f)[0],S.fraction(g)[0]
D=35*x**3-60*x*x+30*x-4
B=30*x*x-25*x+4
C=175*x**3-240*x*x+120*x-16
assert S.expand(P(x)+4*D)==0
assert S.expand(S.resultant(F,G,y)-6400*B**3*D**4*C)==0
assert S.Poly(B,x).is_irreducible and S.Poly(C,x).is_irreducible
for M in (B,C):assert S.degree(S.gcd(D,M),x)==0
for M in (B,C):
    a=S.CRootOf(M,0)
    K=S.QQ.algebraic_field(a)
    r=S.gcd(S.Poly(F.subs(x,a),y,domain=K),S.Poly(G.subs(x,a),y,domain=K)).monic()
    assert r==S.Poly(y+a-Q(5,6)if M==B else 1,y,domain=K)
print("Original second-row compatibility: exact resultant and both full quotient gcds, including the leading-degree-drop branch.")

# The third old row's origin tap is recovered from its literal cubic cardinal.
Y=Q(5,6)-x
hz=mu*P(z)
d3=hz*(3*x/2+(z-x)/(240*mu))
a0=-((z**4/4+d3)-(x+Y+z)*(z**3/3+hz)+(x*Y+x*z+Y*z)*z**2/2-x*Y*z*z)/(x*Y*z)
R=S.cancel(z*(mu*(16*z-120*z*z/2+240*(z**3/3+hz)-140*(z**4/4+d3)-16*a0)-hz*(5*x/6-z/3)))
A,L=S.fraction(R)
A,L=S.rem(A,B,x),S.rem(L,B,x)
assert S.degree(S.gcd(L,B),x)==0
assert S.degree(S.gcd(15*x-4,B),x)==0
H=S.expand(4*(15*x-4)*(z-1)**2*(z-x)*(z-Y)/3)
assert S.rem(S.expand(A-H*L),B,x)==0
print("Original third-row marked remainder: exactly 4(15x-4)(z-1)^2(z-x)(z-y)/(3z).")
