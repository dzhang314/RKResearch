"""Exact three original low gates on the symmetric pair head."""
import sympy as s
x,r=s.symbols('x r')
p=s.Rational(1,5); u=1-r;v=1-p
m=(715*x**6 - 2145*x**5 + 2431*x**4 -1287*x**3 +319*x*x-33*x+1)/715
g=x*m*p*p/(6*m.subs(x,p))
can=s.cancel
def fit(xs,ys):
    F=0
    for i,a in enumerate(xs):
        h=s.prod(x-t for j,t in enumerate(xs)if i!=j)
        F+=h*can(ys[i]/h.subs(x,a))
    return can(F)
def A(t,xs,T,f):
    F=s.Poly(s.rem(f,s.prod(x-a for a in xs),x),x)
    return can(sum(F.nth(j)*T[j].subs(x,t)for j in range(len(T))))
G=lambda t:g.subs(x,t)
T=[x,x*x/2,x**3/3+g]
rr=A(r,[0,p,r],T,x**3)
Rat=fit([p,r],[3*p/2,can((rr-r**4/4)/G(r))])
H=fit([p,r],[p/2,can(A(r,[0,p,r],T,g)/G(r))])
T.append(can(x**4/4+g*Rat))
U=can(A(u,[0,p,r,u],T,g)-G(u)*H.subs(x,u))
Q4=fit([p,r,u],[s.Rational(9,5)*p*p,
    can((A(r,[0,p,r],T[:3],x**4)-r**5/5)/G(r)),
    can((A(u,[0,p,r,u],T,x**4)-u**5/5)/G(u))])
S0=fit([p,r,u],[p*p/2,can(A(r,[0,p,r],T[:3],x*g)/G(r)),
    can(A(u,[0,p,r,u],T,x*g)/G(u))])
TT=[*T,can(x**5/5+g*Q4)]
V=can(A(v,[0,p,r,u,v],TT,g)-G(v)*H.subs(x,v))
S=can(A(v,[0,p,r,u,v],TT,x*g)-G(v)*S0.subs(x,v))
P=[s.Poly(f.as_numer_denom()[0],r)for f in [U,V,S]]
h=s.Poly(8125*r**4-16250*r**3+10075*r**2-1950*r+63,r)
assert all(f.rem(h).is_zero for f in P)
assert all(s.Poly(f.as_numer_denom()[1],r).gcd(h).degree()==0 for f in [U,V,S])
assert s.Poly(m.subs(x,r),r).gcd(h).degree()==0
assert s.Poly(m.subs(x,1-r),r).gcd(h).degree()==0
assert s.expand(m-m.subs(x,1-x))==0
cd=s.Poly(m-m.subs(x,p),x)
assert cd.rem(s.Poly((x-p)*(x-v)*h.as_expr().subs(r,x),x)).is_zero
print("The true fourth G, fifth G and independent fifth YG polynomial residuals share the exact simple guarded symmetric quartic.")
