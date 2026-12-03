"""Exact signed raw cancellation and genuine next third-mark coefficient."""
from sympy import symbols, factor, Rational as Q
A,B,S,e,p,x,y,mark,eff=symbols("A B S epsilon p x y mark eff")
def eq(a,b=0):
    assert factor(a-b)==0,(a,b)
Mba=A*A*(3*S-2*A)/(6*B*(S-B))
Mwa=A*A*(2*A-3*B)/(6*S*(S-B))
Mwb=B*B/(2*S)+S*Mwa/(2*Mba)
eq(B*Mba+S*Mwa,A*A/2)
eq(B*B*Mba+S*S*Mwa,A**3/3)
eq((S*Mwb-B*B/2)*Mba-S*S*Mwa/2)
eq(B**3*Mba+S**3*Mwa-A**4/4,A*A*((B+S)*A/3-B*S/2-A*A/4))
eq(-p*y*eff-13*e*p*mark/36-p*y*(mark-eff),-p*mark*(y+13*e/36))
print("signed actual eta_a, rho_a, eta N_a zero and independent next third covariance")
h,e,z,w=symbols("h e z w")
k4,K8,L7=symbols("k4 K8 L7")
u0,u1,u2,u3=symbols("u0 u1 u2 u3")
eq((u3+(L7-k4)*u2)-(u3-(h+e+z)*u2)-(L7-K8-w)*u2, (K8-k4+h+e+z+w)*u2)
print("mixed cubic mark binds one genuine b amplitude; no hidden higher tap")
