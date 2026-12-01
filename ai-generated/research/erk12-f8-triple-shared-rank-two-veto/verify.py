"""Signed/exterior rank-two necessary ratios and actual receiving impossibility."""
from pathlib import Path
from hashlib import sha256
import os
import sympy as S
sibling=Path(os.getenv('RK_RANK_ONE_PACKET',str(Path(__file__).resolve().parent.parent/'erk12-f8-triple-shared-rank-one-veto')))
assert sha256((sibling/'README.md').read_bytes()).hexdigest()=='ea0b051f0a6d5d38b41a7b6f5fbb1f5b0411525fa9e8b663753e79e187296a58'
assert sha256((sibling/'verify.py').read_bytes()).hexdigest()=='c8091e468c85d82681da8261bd34a78472e96c68e75eb2a6a087e4b12a78c956'
p,r,t,s,Y=S.symbols('p r t s Y')
Q=S.Rational
eq=lambda x,y=0:S.cancel(x-y)==0
raw=S.diff(Y**2*(Y-p)*(Y-r)*(Y-t),Y).expand()
assert eq(raw.coeff(Y,3),-4*(p+r+t))
P3=(Y-p)*(Y-r)*(Y-t)
nodes=(p,r,t)
lag=lambda x:S.cancel(P3/(Y-x))/S.diff(P3,Y).subs(Y,x)
Q3=lambda x:4/(x*x*S.diff(P3,Y).subs(Y,x))
Mu=lambda x,j: x**(j+1)/(j+1)
for j in (1,2,3,4):
    w=S.cancel(sum(Q3(x)*Mu(x,j)for x in nodes))
    assert eq(w,(0,0,1,Q(4,5)*(p+r+t))[j-1])
    assert eq(w.subs(t,-p-r),int(j==3))
assert all(eq(Q3(x)*x*x/((1-x)*lag(x).subs(Y,1)),
              4/((1-p)*(1-r)*(1-t)))for x in nodes)
print('nonzero highest covector forces p+r+t=0; actual primal clock pairing gives evaluated barycentric ratio R_j = k y_j^2/(1-y_j)')

ell=lambda f:S.cancel(((r-Y)*f.subs(Y,p)+(Y-p)*f.subs(Y,r))/(r-p))
L3=lambda f:S.cancel(sum(lag(x)*f.subs(Y,x)for x in nodes))
I=lambda f:S.integrate(f,Y).subs(Y,Y)-S.integrate(f,Y).subs(Y,0)
f2=Y**2
f13=Y+Y**3/(p*r*t)
for f in (f2,f13):
    a=S.cancel((1-Y)*f/Y**2)
    t_input=S.cancel((a-ell(a)).subs(Y,t))
    assert eq(t_input.subs(t,-p-r))
B2=S.cancel((1-Y)*I(f2)/Y**2)
assert eq(B2,Y*(1-Y)/3) and eq(B2-L3(B2))
# Bound the normalized real scalar read at the first genuinely receiving row:
kappa=s*s/(1-s)
assert eq(I(f2).subs(Y,s)-kappa*L3(B2).subs(Y,s))
B13=S.cancel((1-Y)*I(f13)/Y**2)
assert eq(B13-L3(B13),-P3/(4*p*r*t))
R=S.cancel(I(f13).subs(Y,s)-kappa*L3(B13).subs(Y,s))
assert eq(R,-kappa*(s-p)*(s-r)*(s-t)/(4*p*r*t))
print('both actual donor reads zero, first forces R_s/k=s^2/(1-s), second requires nonzero primitive read -R_s(s-p)(s-r)(s-t)/(4 k p r t)')
