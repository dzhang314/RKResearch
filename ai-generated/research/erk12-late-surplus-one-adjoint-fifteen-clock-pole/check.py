import sympy as S
r,t,x=S.symbols('r t x')
D=132*t**5-330*t**4+300*t**3-120*t**2+20*t-1
F=x*D.subs(t,x)
q=S.sqrt(15)/5
g=[t*(1-q)/2,t/2,t*(1+q)/2]
E=S.Poly(S.expand(sum(w*F.subs(x,a)*S.prod(r-b for b in g if b!=a)
                        for w,a in zip((5,8,5),g))),r)
A,B,C=[S.rem(f,D,t) for f in E.all_coeffs()]
expectedA=-S.Rational(3,400)*(6450*t**4-12540*t**3+8240*t**2-2042*t+145)
disc=S.rem(B*B-4*A*C,D,t)
expected_disc=S.Rational(3,6814720000)*(4174619706*t**4-6170654580*t**3
                    +2974832900*t**2-524467530*t+26847805)
assert S.expand(A-expectedA)==0 and S.expand(disc-expected_disc)==0
assert S.gcd(A,D)==1
Ehalf=S.factor((A*r*r+B*r+C).subs(t,S.Rational(1,2)))
assert S.expand(Ehalf+S.Rational(3,6400)*(314*r*r-121*r+15))==0
assert S.discriminant(314*r*r-121*r+15,r)==-4199
assert S.Poly(D,t).count_roots(0,1)==5
for lo,hi in ((84,85),(265,266),(734,735),(915,916)):
    a,b=S.Rational(lo,1000),S.Rational(hi,1000)
    assert S.Poly(D,t).count_roots(a,b)==1
    assert S.Poly(disc,t).count_roots(a,b)==0 and disc.subs(t,a)>0
print("Quadratic marker projection: exact. Leading coefficient is coprime to the fixed quintic.")
print("Midpoint polynomial 314*r^2-121*r+15: discriminant -4199; no real candidate.")
print("Four other interior donor nodes: Sturm-isolated, two distinct real pole candidates each.")
