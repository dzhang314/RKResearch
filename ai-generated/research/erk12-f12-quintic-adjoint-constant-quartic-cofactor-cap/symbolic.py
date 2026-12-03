"""Exact leading signs, raw reductions, and the two incompatible norm equations."""
from sympy import Poly, Rational as rat, expand, symbols

X, T, a, u, alpha, beta, c, delta, H = symbols("X T a u alpha beta c delta H")
b = symbols("b:4")
q = symbols("q:5")
U = u*X**4 + sum(v*X**i for i,v in enumerate(b))
Q = X**5 + sum(v*X**i for i,v in enumerate(q))
R = (X+a)*Q+U
assert expand(X*Q-R+a*Q+U) == 0
assert expand(X**2*Q-(X-a)*R-a*a*Q+(X-a)*U) == 0
E = (1-X)*Q
assert expand(X*E+a*E+(1-X)*U-(1-X)*R) == 0
Ut,Qt = (expand(v.subs(X,1-T)) for v in (U,Q))

def op(f):
    return expand(sum(v*T**(i+1)/(i+2) for (i,),v in Poly(f,T).terms()))

left = expand(op(Ut)-(alpha+beta*T+delta*T*T)*Ut-(c+u*delta*T)*Qt)
assert left.coeff(T,6) == 0
assert left.subs(delta,0).coeff(T,5) == c-beta*u+u*rat(1,6)
assert expand(op(op(Ut))-T*op(Ut)+op(T*Ut)) == 0
# The monic Jacobi relation keeps, rather than drops, the epsilon coefficient.
A,B,D,epsilon = symbols("A B D epsilon")
assert expand((A*epsilon+B*0+D*u*epsilon).subs(A,1-D*u)-epsilon) == 0
print("original first three raw marks; true T^6 slope and T^5 coefficient")

# Normalize both equations by the same nonzero H/6 to compare leading signs.
u5_du=expand((c-beta*u)*H).subs(c,u*(beta-rat(1,6))).expand()
assert u5_du == -u*H/6
r4_t_du = -u5_du
r4_dtu = -u*H/6
assert expand(r4_t_du-(1+beta)*r4_dtu) == expand(u*H*(2+beta)/6)
c_from_leading = u*(beta-rat(1,6))
c_from_pairing = u*(beta+2)
assert expand((c_from_pairing-c_from_leading)*H/6) == 13*u*H/36
print("uneliminated high moments force a nonzero discrepancy 13*u*H/36")
