"""Early proper-clean exclusion for the two-pool interposed ghost geometry."""
import sys
import sympy as S
mode=sys.argv[1]
x,b,c,a,e,s,t=S.symbols("x b c a e s t")
R=S.QQ.frac_field(b,c)
P=lambda f:S.Poly(f,x,domain=R)
Q=P(x*x-S.Rational(6,5)*x+S.Rational(3,10))
I=P(x*x*(x-1)*(5*x-3)/20)
f=P(x*(x-1)*(x-b)*(x-c))
v=(f*I.invert(Q))%Q
assert S.cancel(v.eval(S.Rational(7,8))-5*(14*b*c-11*b-11*c+9)/3)==0
assert S.cancel((P(x)*v%Q).eval(S.Rational(7,8))-5*(22*b*c-18*b-18*c+15)/6)==0
G=84*e-7
C=x**3+(12-156*e)/G*x*x+(84*e-6)/G*x+(4-60*e)/(5*G)
for k in range(3):
    assert S.cancel(S.integrate(x**(k+1)*C,(x,0,1))-e*C.subs(x,1))==0
assert S.cancel(a*(2*(14*t/a-11*a*(s-a)+9*a*a)
                   -a*(22*t/a-18*a*(s-a)+15*a*a)) -
                 (-33*a**4+(40+18*s)*a**3-22*s*a*a-22*t*a+28*t))==0
print("Exact two-pool graph evaluation and the three-donor clean cubic checked.")
D=S.Poly(S.diff(S.legendre(7,2*x-1),x),x)
for prime, expected in ((1237,69),(1361,144)):
    dp=S.Poly(D.as_expr(),x,modulus=prime)
    assert dp.degree()==6
    roots=[z for z in range(prime) if int(dp.eval(z))%prime==0]
    assert len(roots)==6 and all(z not in (0,1) for z in roots)
    N=1
    for z in roots:
        q=dp.exquo(S.Poly(x-z,x,modulus=prime))
        J=sum(int(q.nth(i))*pow(z,i+2,prime)*pow(i+2,-1,prime) for i in range(6))
        E=J*pow((z*z*int(q.eval(z)))%prime,-1,prime)%prime
        d=(84*E-7)%prime
        assert d and E
        a0=(12-156*E)*pow(d,-1,prime)%prime
        c0=(4-60*E)*pow(5*d%prime,-1,prime)%prime
        v=S.Poly(x**3+a0*x*x+(84*E-6)*pow(d,-1,prime)*x+c0,x,modulus=prime)
        w=S.Poly(-33*x**4+(40-18*a0)*x**3+22*a0*x*x+22*c0*x-28*c0,x,modulus=prime)
        if mode=="fast":
            res=int(v.resultant(w))%prime
        else:
            aa=v.all_coeffs();bb=w.all_coeffs()
            rows=[[0]*i+aa+[0]*(3-i) for i in range(4)]
            rows += [[0]*i+bb+[0]*(2-i) for i in range(3)]
            res=int(S.Matrix(rows).det(method="domain-ge"))%prime
        assert res
        N=N*res%prime
    assert N==expected
    print(prime,"product of actual early clean contact resultants",N)
print("Interposed two-pool early proper-clean comparison excluded exactly.")
