"""Optional exact first gate for order 0,1,r,u,z,1."""
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dirk14-later-repeat-reverse-eleven"))
from square import F,r,u,S,Y,J,a,ev,dp,fit,g1,g2,la,hr,hu,Q,P,M4,br,bu,cs
p3=fit([F(0),F(1),r,u],[F(0),F(0),hr,hu])
L3=Y*(Y-r)*(Y-u)
D=(1-r)*(1-u)*(1-Y)-g1*(la*(a(L3,2)-Y)+P)
N=g1*(J(Y*L3)-Y*J(L3))
L=la*a(p3,3)-Q
A=la*a(M4,3)+P
G=M4*(D**2*J(p3)+N*D*L)+(N-p3*D)*(D*J(M4)+N*A)

D0=r*r-4*r*u+u*u
T0=D0*Y+r*u*(r+u)
assert G==Y**4*(Y-r)**2*(Y-u)**2*(Y-1)*(r-1)*T0**2/(1200*(r-2*u)*(2*r-u)**2)
v=-r*u*(r+u)/(r*r-4*r*u+u*u)
hv=ev(N,v)/ev(D,v)
vs=[F(1),r,u,v]
ls=cs(vs)
rr=[ev(J(p),v)+hv*(la*a(p,3)+ev(P,v)*a(p,4)) for p in ls]
assert hv==g1*rr[0]
ar=[v-sum(rr),*rr]
tt=[F(0),*vs]
hh=[F(0),F(0),hr,hu,hv]
src=[br,bu,ar]
dt=[r,u,v]
ht=[hr,hu,hv]
C=fit(dt,[(dp(row,[y**5 for y in tt])-x**6/6)/h for x,h,row in zip(dt,ht,src)])
R=fit(dt,[dp(row,[x*h for x,h in zip(tt,hh)])/h for h,row in zip(ht,src)])
M5=M4*(Y-v)
ss=lambda p:a(p,2)+3*a(p,3)/2+9*a(p,4)/5+2*a(p,5)
den=(la*a(M5,3)+ev(P,F(1))*a(M5,4)+ev(C,F(1)))
num=-(ev(J(M5),F(1))+g2*ss(M5))
ll0=[ev(J(p),F(1))+g2*ss(p) for p in ls]
ll1=[la*a(p,3)+ev(P,F(1))*a(p,4) for p in ls]
hvals=[F(0),hr,hu,hv]
cf0=dp(ll0,[(x-1)*h for x,h in zip(vs,hvals)])
cf1=dp(ll1,[(x-1)*h for x,h in zip(vs,hvals)])+ev(Q-R,F(1))
fR=cf0*den+cf1*num

p2=5*r*r-14*r*u+5*u*u
assert hv == -r**3*u**3*(r+u)**2*(2*r-u)*p2/(36*(r-1)*D0**4)
assert fR == (r-1)*(u-1)*(D0*(1-v))**3/(30*(r-2*u)*(2*r-u)*D0*p2)
print("Exact third-singleton square and simultaneous drop would force z=1.")
