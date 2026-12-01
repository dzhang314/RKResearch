"""Exact affine-guard and scaled-plane identities for a truthful raw-five old horizon."""
import sympy as S
Q=S.Rational
n,v,Y,l,r=S.symbols("n v Y l r")
num=-2*n*(n+1)
den=(n-3)*(3*n-1)
assert S.expand(num-den+(n-1)*(5*n-3))==0
assert (3*n**5-5*n**4+(5*n-3)*v).subs(n,Q(3,5))!=0
assert not num.subs(n,0)
print("Forced old z*=1 gives only n=1 or the affine pole n=3/5, retained explicitly")

S0=Y**2*(Y-r)**2
I=lambda f,x:S.integrate(f,(Y,0,x))
D=S.diff(S0*(Y-l),Y)
assert S.factor(D.subs(Y,0))==0 and S.factor(D.subs(Y,r))==0
assert I(S0,r)==r**5/30
assert S.cancel(I(S0,l)/I(S0,r)-(l/r)**3*(6*(l/r)**2-15*(l/r)+10))==0
assert S.expand(I(D,r))==0 and S.expand(I(D,l))==0
assert S.expand(6*n*n-15*n+10-(6*(n-Q(5,4))**2+Q(5,8)))==0
print("Truthful old low measure nonzero, exact scaled S_r and derivative basis and all signed first-clock mean guards")
