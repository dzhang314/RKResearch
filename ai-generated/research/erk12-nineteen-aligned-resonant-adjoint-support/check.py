"""Original compensated primitive and exact physical fixed-node gcd."""
import sympy as s

X,t,z = s.symbols("X t z", nonzero=True)
xi=2*t
U=X**2*(X-xi)**2/4
P=X*(X-t)*(X-xi)
eq=lambda f,g:s.cancel(f-g)==0
assert eq(s.diff(U,X),P)
for node,ratio in ((t,-4/t**2),(z,4*t/(z**2*(z-xi))),(xi,1/t**2)):
    assert eq(ratio*U.subs(X,node),t*(node-xi))
    assert eq(P.subs(X,node)*(node-z),0)
Pstar=s.diff((X-z)*U,X)
assert eq(Pstar,(X-z)*P+U)
assert eq(Pstar.subs(X,0),0) and eq(Pstar.subs(X,xi),0)
assert eq(Pstar.subs(X,z),z**2*(z-xi)**2/4)
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
assert eq(D.subs(X,1-X),-D)
H=(X-1)*D
g=s.gcd(H,H.subs(X,2*X))
assert eq(g,2*X-1)
res=s.resultant(s.cancel(H/g),s.cancel(H.subs(X,2*X)/g),X)
assert res==2**5*3**6*7**5*11**2*43*131
print("compensated primitive:", s.factor((X-z)*U))
print("physical doubled-label gcd:",g)
print("coprime residual resultant:",res)
