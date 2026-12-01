"""Exact moment identities for the real ERK12 cubic-old endpoint-release exclusion."""
import sympy as S
X,h,t,l,r=S.symbols("X h t l r")
I=lambda p,x:S.integrate(p,(X,0,x))
P=X*(X-1)
eta=t*t*(3*h-2*t)/h**3
xi=t*t*(t-h)/h**2
assert S.cancel(eta*I(X,h)+xi*h-I(X,t))==0
assert S.cancel(eta*I(X*X,h)+xi*h*h-I(X*X,t))==0
assert S.cancel(I(X**3,t)-eta*I(X**3,h)-xi*h**3)==t**4/4-h*t**3/2+h*h*t*t/4
assert S.cancel(I(X**3,t)-eta*I(X**3,h)-xi*h**3-t*t*(t-h)**2/4)==0
print("exact old chronological pair: independent degree-four primitive t²(t-h)²/4")

def det_at(f,g,a,b):
    return S.factor(I(f,a)*I(g,b)-I(g,a)*I(f,b))
J0=X*X*(X-l)
J1=X*J0
assert S.factor(det_at(J0,J1,t,l)-l**4*t**3*(t-l)**2/60)==0
V0=X*(X-r)*(X-l)
V1=X*V0
assert S.factor(det_at(V0,V1,t,l)-l**3*t*t*(t-l)**2*(-3*l*r+2*l*t+5*r*r-4*r*t)/120)==0
assert S.factor(det_at(V0,V1,t,l).subs(r,l)+l**4*t*t*(t-l)**3/60)==0
assert S.factor(det_at(X*(X-r),X*X*(X-r),r,l)+r**3*l*l*(r-l)**2/24)==0
print("actual second-row and pair-covector determinants: nonzero κ, r≠l, independent I_r and I_l")

G=X**5-S.Rational(5,2)*X**4+S.Rational(25,11)*X**3-S.Rational(10,11)*X**2+S.Rational(5,33)*X-S.Rational(1,132)
assert S.expand(G.subs(X,1-X)+G)==0
assert G.subs(X,1)==S.Rational(1,132)
assert all(I(P*G*X**j,1)==0 for j in range(5))
S0=P*P
assert I(S.diff(S0,X),1)==0 and S.expand(I(S.diff(S0,X),t)-t*t*(t-1)**2)==0
print("exact scalar parity/orthogonality and full-H last primitive separation")
