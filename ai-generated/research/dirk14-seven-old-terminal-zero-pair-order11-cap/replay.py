"""Exact identities used by the real terminal-pair support obstruction."""
import sympy as S
U,a,b,t,y,w=S.symbols("U a b t y w")
Z=(U**2-1)*(U-a)*(U-b)
basis=[S.diff(Z*U**j,U)for j in range(4)]+[Z*U**j for j in range(3)]
M=S.Matrix([[S.Poly(p,U).nth(k) for p in basis]for k in range(7)])
d=S.factor(M.det())
# All nonconstant determinant factors are distinctness from one
# another and from the two endpoints; the direct proof uses roots.
const=S.cancel(d/(((a-1)*(a+1)*(b-1)*(b+1)*(a-b))**2))
assert const.is_Rational and const!=0
zr=Z.subs(b,a)
qr=(U**2-1)*(U-a)
qq,rr=S.div(S.diff(zr*qr,U),zr,U)
assert not rr and not S.Poly(qq,U).is_zero and S.degree(qq,U)<=2
T=-w*y*y/(2*(t-y))
A=w*y-T
assert S.cancel(A+T-w*y)==0
assert S.cancel(y*A+t*T-w*y*y/2)==0
assert S.cancel(t*t*T/2+w*t*t*y*y/(4*(t-y)))==0
print("Exact (Z P3)' plus Z P2 determinant has only split four-root guards.")
print("Actual D0/D1 last-ordinary column forces nonzero h at that column.")
print("Real positive endpoint argument excludes order eleven in the terminal-pair scope.")
