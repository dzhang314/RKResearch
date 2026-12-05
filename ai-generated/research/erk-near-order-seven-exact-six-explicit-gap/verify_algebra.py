#!/usr/bin/env python3
"""Symbolic replay of the exact formulas used by the concrete gap certificate."""
import sympy as s
Q=s.Rational
R,u,J_a,J_v,T_e,k,w,v,t,z,x,a,l=s.symbols("R u J_a J_v T_e k w v t z x a l")
S=R**2+2*R+6
chi=7*R/S
lam=Q(2,3)+1/(3*(R+1))
gam=1/(360*(R+1)*chi)
def check(f,g):
    assert s.factor(f-g)==0, (f,g)
check(s.solve(gam*7*k*R+(R+3)/60-lam*(3*R+8)/120,k)[0],(R+6)/S)
check(s.solve(chi*(2-(6+R)*u)-J_a+7*u,u)[0],S*(2*chi-J_a)/(14*(2*R-3)))
check(s.solve(gam*(J_v-7*v)+Q(1,60)-v/40-lam*(Q(1,40)-v/24),v)[0],
      S*(3*chi-J_v)/(14*(2*R-3)))
check(s.solve(7*w+3*chi*((R+2)-2*w*(R+1))/R-T_e,w)[0]-1,
      (T_e-7+3*chi)/(chi*(R-4)))
check(Q(1,840)+Q(1,336),Q(1,240))
print("Exact determinant-reduced clock formulas pass.")
D=(t-u)*(t-v)
check(s.diff(-t*(t-l)/D,t),((u+v-l)*t*t+u*v*(l-2*t))/(D*D))
F=((6+R)*t*t-2*t)/a
H=t*(t-u)*(t-v)
T=(t-w)*(t-x)*(t-1)
check(F*t*t*(t-k)/((t-k)*T),t**3*((6+R)*t-2)/(a*T))
check((1-t)*(t-l)*t*t*(t-k)/((t-k)*H), (1-t)*t*(t-l)/D)
for r0,k0,lam0,target in [(2,Q(4,7),Q(7,9),Q(1,945)),(3,Q(3,7),Q(3,4),Q(1,840))]:
    g=t**3*(t-k0)
    remainder=-(1-lam0)*(t-1)-lam0*(t-1)**2
    check(s.integrate(g*remainder,(t,0,1)),target)
    print(f"R={r0}: linear final tail moment {target}>0.")
for n in range(7):
    for m in range(7-n):
        check(s.integrate(t**n*(t-1)**m,(t,0,1)),(-1)**m*s.factorial(n)*s.factorial(m)/s.factorial(n+m+1))
print("Factored quotient identities, tail derivative, and exact beta integrals pass.")
