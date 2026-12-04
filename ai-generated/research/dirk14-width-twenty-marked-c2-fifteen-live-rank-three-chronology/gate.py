"""Exact two-clean crossed primitives and the two-pooled interposed branch."""
import sys
import sympy as S

mode=sys.argv[1]
x,a,z=S.symbols("x a z")
D=S.QQ.frac_field(a)
P=lambda f:S.Poly(f,x,domain=D)
def J(f):
    if mode=="fast":
        y=S.Poly(f,x)
        return S.expand(sum(c*x**(m[0]+1)/(m[0]+1) for m,c in y.terms()))
    return S.expand(S.integrate(f,(x,0,x)))

q=x*x-S.Rational(6,5)*a*x+S.Rational(3,10)*a*a
p=x*q
i,k,h=J(p),J(x*p),J(J(p))
assert S.expand(i-x*x*(x-a)*(5*x-3*a)/20)==0
assert S.expand(k-x**3*(x-a)*(2*x-a)/10)==0
assert S.expand(h-x**3*(x-a)**2/20)==0
eq=(x-a)*p*h-i*(k-a*i)
assert S.expand(eq-3*a*x**4*(x-a)**4/400)==0
assert S.cancel(p.subs(x,a)-a**3/10)==0
assert P(p).gcd(P(i))==P(x)
r=7*a/8
assert P(k-(8*x-2*a)*i/5)%P(q)==P(0)
assert P(i).gcd(P(q))==P(1)
assert P(k-a*i).gcd(P(q))==P(1)
assert S.cancel(q.subs(x,r)-S.Rational(1,64)*a*a)==0
P2=lambda f:S.Poly(f,x,domain=S.QQ.frac_field(z))
pold=x*(x-z)*(x-z/2)
assert P2(J(pold))==P2(x*x*(x-z)**2/4)
print("Exact Jacobi two-clean residual equals 3 a b^4 (b-a)^4 / 400.")
print("Single pooled feed and all-early two-feed reductions verified.")
print("The sole interposed two-feed clock is 7a/8 with literal diagonal -a/8; the next dirty clock cannot be either ghost root.")
