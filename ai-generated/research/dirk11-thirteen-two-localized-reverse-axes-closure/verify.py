"""Independent exact scalar identities for the two-localized-axis cut."""
import sympy as S
Y,a,b,v,q,r,k,d,m,n,w=S.symbols("Y a b v q r k d m n w")
P=Y*(Y-v)*(a*Y+b)
F=S.integrate(P,Y)
J=S.integrate(Y*P,Y)
assert S.expand(F.subs(Y,v)+v**3*(a*v+2*b)/12)==0
assert S.expand(F.subs(b,-a*v/2)-a*Y**2*(Y-v)**2/4)==0
assert S.expand(J.subs({Y:v,b:-a*v/2})+a*v**5/120)==0
Q=Y*(Y-q)*(Y-r)
IQ=S.integrate(Q,Y); JQ=S.integrate(Y*Q,Y)
assert S.expand(IQ.subs(Y,q)-q**3*(2*r-q)/12)==0
assert S.expand(IQ.subs(r,q/2)-Y**2*(Y-q)**2/4)==0
assert S.expand(JQ.subs({Y:q,r:q/2})+q**5/120)==0
# The two same-clock rows, with the second weight even allowed zero.
assert S.expand(S.Matrix([[k*m,-m*d],[n,-w*d]]).det()-m*d*(n-k*w))==0
print("Exact square primitive and first departure determinant; no nonzero second weight assumed.")
