import sympy as S
x=S.Symbol("X")
P=16-120*x+240*x*x-140*x**3
J=lambda p:S.Poly(p,x).integrate().as_expr()
Q=x*(1-x)*P
U=J(x*P)
assert P.subs(x,0)==16 and P.subs(x,1)==-4
assert U.subs(x,0)==U.subs(x,1)==0
assert S.degree(Q,x)==S.degree(U,x)==5
assert S.degree(S.gcd(U,P),x)==0
V=J(Q)*U-J(U)*Q
assert S.expand(3*V-32*x**4*(x-1)**4*(7*x*x-7*x+2))==0
assert S.expand(4*(7*x*x-7*x+2)-(7*(2*x-1)**2+1))==0
print("Two literal scalar-null inputs; exact no-third-distinct-clock primitive determinant.")
