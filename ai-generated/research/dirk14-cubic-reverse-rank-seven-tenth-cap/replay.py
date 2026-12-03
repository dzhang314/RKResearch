import sympy as S
t=S.Symbol("t")
Q=t*(t-1)*(5*t*t-5*t+1)
U=t*(t-1)*(14*t**3-21*t*t+9*t-1)
J=lambda p:S.Poly(p,t).integrate().as_expr()
for P in (Q,U):
    assert P.subs(t,0)==P.subs(t,1)==J(P).subs(t,1)==0
assert S.expand(3*(J(Q)*U-J(U)*Q)-t**4*(t-1)**4*(7*t*t-7*t+2))==0
assert S.expand(4*(7*t*t-7*t+2)-7*(2*t-1)**2-1)==0
print("Full old F7 forces the exact unchanged scalar primitive/self determinant at the first measured tenth.")
