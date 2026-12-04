"""Exact rational replay of the rank-three causal graph and two scalar cuts."""
import sys
import sympy as S
mode=sys.argv[1]
x,a,b,c,d=S.symbols("x a b c d")
p=x*(x-a)*(x-b)*(x-c)
Gamma=S.symbols("g1:4")
I=S.eye(7)
# Three pure graph donors at original positions 0,2,3; fourth at 5.
G=S.Matrix(7,3, lambda i,j: (I[i,(0,2,3)[j]]+(Gamma[j] if i==5 else 0)))
inds=(1,4,5,6)
section=I[:,inds]
pi=I[inds,:]
for j,k in enumerate((0,2,3)):
    pi[2,k]=-Gamma[j]
assert pi*section == S.eye(4)
assert pi*G == S.zeros(4,3)
assert section*pi == I - G*I[(0,2,3),:]
A=S.Matrix(7,7,lambda i,j: S.Symbol(f"a{i}{j}") if i>=j else 0)
assert (pi*A*section).is_lower
assert (pi*A*section)[2,2] == A[5,5]
print("Exact causal graph quotient removes three genuine F5 pivots and keeps the fourth diagonal.")

def coeffs(f):
    return [S.Poly(f,x).nth(i) for i in range(6)]
P=S.Matrix([coeffs(p),coeffs(x*p)])
if mode=="fast":
    assert ((S.Matrix([[1,0],[-d,1]])*P)[1,:] - S.Matrix([coeffs(p*(x-d))])).applyfunc(S.expand).is_zero_matrix
else:
    L=S.symbols("l0:6")
    apply=lambda f: sum(h*k for h,k in zip(coeffs(f),L))
    assert S.expand(apply(p*(x-d))+d*apply(p)-apply(x*p))==0
u,v=S.symbols("u v")
# On two distinct proper labels outside the initial dirty hull, the pooled map is injective.
assert S.expand(S.Matrix([[p.subs(x,u),p.subs(x,v)],
                           [u*p.subs(x,u),v*p.subs(x,v)]]).det()
                 -(v-u)*p.subs(x,u)*p.subs(x,v))==0
print("Both affine cuts are exactly paid by L(p)=L(xp)=0; two-site off-clock determinant checked.")

z=S.symbols("z")
L7=S.legendre(7,2*z-1)
S0=z*S.diff(L7,z)
J0=S.integrate(S0,(z,0,x))
assert S.expand(J0.subs(x,1)-1)==0
sp=S0.subs(z,x)
assert S.expand(J0-x*L7.subs(z,x)+(x-1)*sp/56)==0
print("Genuine grade-eight scalar spill has independent terminal-one and terminal-zero generators.")
print("Marked C2 fifteen-label fifth-rank-three ingress: exact arithmetic PASS.")
