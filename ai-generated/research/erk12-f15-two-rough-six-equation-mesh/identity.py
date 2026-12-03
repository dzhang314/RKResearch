"""Exact Jacobi-pencil reduction with only guarded polynomial cancellations."""
import sympy as S
X,a,z,w,b=S.symbols("X a z w b")
J=[S.Poly(S.jacobi(n,1,1,2*X-1),X).monic().as_expr()for n in range(7)]
H=[S.integrate(X*(1-X)*p*p,(X,0,1))for p in J]
Q=J[5]+b*J[4]
assert H[4]==S.Rational(1,582120)
R=lambda p,q:S.cancel(p-q)==0
assert R(J[5],(X-S.Rational(1,2))*J[4]-H[4]/H[3]*J[3])
assert R(J[6],(X-S.Rational(1,2))*J[5]-H[5]/H[4]*J[4])
Ker=sum(J[n]*J[n].subs(X,a)/H[n]for n in range(4))
assert R((X-a)*H[3]*Ker,J[4]*J[3].subs(X,a)-J[3]*J[4].subs(X,a))
def clear(p):
    return S.rem(S.expand(p),Q,X)
# At a root of Q, clear the two evaluated denominators before reduction.
assert clear((X-a)*H[4]*Ker+(X-a)*J[4]*J[4].subs(X,a)+Q.subs(X,a)*J[4])==0
expr=lambda s:-Q.subs(X,a)/(s-a)-J[4].subs(X,a)
assert R(expr(z)-expr(w),Q.subs(X,a)*(z-w)/((z-a)*(w-a)))
assert clear(J[6]+b*(X-S.Rational(1,2))*J[4]+H[5]/H[4]*J[4])==0
print("exact J3/J4/J5/J6 and Christoffel–Darboux identities; H4 = 1/582120")
print("original denominator-cleared amplitude coefficient Q(a); beta=0 forces a third pencil root if live")
