"""Exact coefficient recurrence and fixed terminal-card minor for the coupled own-fifth residual."""
import sys
import sympy as S
mode=sys.argv[1]
assert mode in ("standard","direct")
x,b,d=S.symbols("x b d")
K=S.QQ.frac_field(b,d)
P=lambda q:S.Poly(q,x,domain=K)
X=P(x)
eq=lambda a,c=0:S.cancel(a-c)==0
D0=1-27*x+225*x**2-825*x**3+1485*x**4-1287*x**5+429*x**6
D=S.Poly(D0.subs(x,d),d,domain=S.QQ)
ell0=b*(1+24*b); ell1=1-2*b-24*b*b
delta=1+24*b
# Downward coefficient recurrence after the physical kernel identities.
# The only recurrence divisions are by b and 1-6b, both paid.
coeff=[S.Integer(0)]*7
coeff[5]=6/(1-6*b)
expected=[-12*b,-7*b,-4*b,-S.Rational(9,5)*b]
for j in (4,3,2,1):
    C=S.cancel(ell1-(j+delta)*(1-(j+1)*b)/S.Integer(j+1))
    assert eq(C,expected[j-1])
    coeff[j]=S.cancel(j*b*coeff[j+1]/C)
Vcoeff=[S.cancel((1-(j+1)*b)*coeff[j]/S.Integer(j+1)+b*coeff[j+1])for j in range(6)]
assert Vcoeff[5]==1
V=P(sum(c*x**j for j,c in enumerate(Vcoeff)))
p=P(sum(coeff[j]*x**j for j in range(1,6)))
Q=P(126*x**4-280*x**3+210*x*x-60*x+5)
U=P((2*b*Q.as_expr()-(42*x**4-70*x**3+35*x*x-5*x))/(42*(6*b-1)))
assert p==X*Q.mul_ground(1/(21*(1-6*b))) and V==(X-P(1))*U
assert (P(ell0+ell1*x)*p-X*X*V.diff()-X*V.mul_ground(delta)).is_zero
assert (p.mul_ground(1-b)-(X-P(1))*p.diff().mul_ground(b)-V-X*V.diff()).is_zero
print("Coupled own-fifth: exact guarded monic quartic and anchored mark recurrence")

# D(dx)/(x-1) has only a remainder D(d), zero at the actual root.
Pd=P(D0.subs(x,d*x)).div(X-P(1))[0]
assert P(D0.subs(x,d*x))==(X-P(1))*Pd+P(D.as_expr())
def red(q):
    if mode=="standard": return q.rem(U)
    # Independent companion-matrix remainder from monomial powers.
    C=S.Matrix(4,4,lambda i,j:(1 if i==j+1 else 0) if j<3 else -U.nth(i))
    v=S.Matrix([1,0,0,0]); r=S.zeros(4,1)
    for j in range(q.degree()+1):
        r+=q.nth(j)*v
        v=C*v
    p=P(sum(S.cancel(r[i])*x**i for i in range(4)))
    assert (q-p).rem(U).is_zero
    return p
cols=[red(q) for q in (Q,X*Q,Pd)]
mat=S.Matrix(3,3,lambda i,j:cols[j].nth(i))
minor=mat.det(method="domain-ge")
E=23023*d**5-70785*d**4+83160*d**3-46200*d*d+11970*d-1134
assert eq(minor,-125*d*E/(21*(6*b-1)**2))
Ep=S.Poly(E,d,domain=S.QQ)
if mode=="standard":
    assert D.gcd(Ep).degree()==0
else:
    m,n=D.degree(),Ep.degree()
    rows=[[0]*i+D.all_coeffs()+[0]*(n-i-1)for i in range(n)]
    rows += [[0]*i+Ep.all_coeffs()+[0]*(m-i-1)for i in range(m)]
    assert S.Matrix(rows).det(method="domain-ge")!=0
print("Coupled own-fifth: fixed terminal-card minor nonzero at all proper D roots")
