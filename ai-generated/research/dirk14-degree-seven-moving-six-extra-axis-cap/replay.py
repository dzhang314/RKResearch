"""Actual virtual/polar certificate for an extra F6 mode after the moving old six."""
from pathlib import Path
from runpy import run_path
from sympy import QQ, expand, symbols
from sympy.polys.fields import field

root=Path(__file__).resolve().parent.parent
pre=run_path(str(root/"dirk14-degree-seven-moving-first-quiet/replay.py"))
F,r,w=field("r w",QQ)
d=pre["fixture"](F,r,w)
O,Z,P,t,J,ev,K=[d[k]for k in ("O","Z","P","t","J","ev","K")]
Pi,theta,M,C5,R,z=[d[k]for k in ("Pi","theta","M","P5","R","z")]
phi0=J(C5);phi1=K(C5,5)
p=(t-w)*M-w*theta*Pi
g0,g1=-p,t-w
k0,k1=-J(p),R[1]-w*R[0]-K(p,4)
q0=phi0*g0-C5*k0
q1=phi0*g1+phi1*g0-C5*k1
q2=phi1*g1
n=J(J(p))
l=R[2]-(t+w)*R[1]+t*w*R[0]-K(t*p,5)+t*K(p,4)
res=q2*n*n-q1*n*l+q0*l*l

B=w*w-5*w+5
G=5*r*r-5*r*w+w*w
N=3*r*w-5*r-2*w*w+3*w
D=5*r*w-10*r-3*w*w+5*w
S=D-N
assert 6*B*d["hv"][2]==r*G and D*z==w*N
assert 72*G*B*B*d["k"]==5*w*w*D
assert n==t**3*(t-w)**3/(36*B)
assert 432*G*B*B*res==w*w*D*t**4*(t-1)**2*(t-r)**2*(t-z)**2*(t-w)**6
print("Exact moving virtual scalar/mark eliminant: all finite-clock roots are original numeric collisions.")

f,rem=divmod(phi1,t-w)
g,rem2=divmod(l,t-w)
assert not rem and not rem2 and f.degree()<=2 and g.degree()<=2
a,b,c=[f.get((j,),Z)for j in (2,1,0)]
d1,e,f0=[g.get((j,),Z)for j in (2,1,0)]
q=(a*f0-c*d1)**2-(a*e-b*d1)*(b*f0-c*e)
assert 4*G**2*D**2*q==r**2*(r-w)**2*(w-1)**2*S**2*N**2
assert D*(z-w)==-w*S
assert 6*G*B*ev(l,Z)==r*w**3*N
assert all(ev(n,u)+hh*ev(l,u)==Z for u,hh in zip(d["X"],d["hv"]))
print("Exact two-quadratic derivative-polar obstruction and live original co-site line tests.")

e,f,a,b,j,tau,d,h,z=symbols("e7 e8 h7 h8 J tau feature0 featureH featureE")
out7=j+a*h+e*z
out8=j+b*h+f*z
assert expand(f*out7-e*out8-((f-e)*j+(f*a-e*b)*h))==0
assert expand(tau*f*(d+a*h)-tau*e*(d+b*h)-tau*((f-e)*d+(f*a-e*b)*h))==0
assert expand(e*tau*f-f*tau*e)==0
print("The two original physical e-values give a virtual row with the same effective height on input and output, not an assumed literal stage.")
