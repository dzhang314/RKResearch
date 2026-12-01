"""Exact delayed first-height repeat curve and actual sixth exits."""
from math import prod
from sympy import QQ, Poly, Rational
from sympy.polys.fields import field
from sympy.polys.rings import ring

F,r,z=field("r z",QQ); x=F.one
O,Z=F.one,F.zero
P,t=ring("t",F)
G,g=ring("g",F)
def ev(p,u):
    return sum((a*(u**j if j else O)for (j,),a in p.items()),Z)
def J(p,u):
    return sum((a*u**(j+1)/(j+1)for (j,),a in p.items()),Z)
def cards(xs):
    return [prod((t-w)/(u-w)for w in xs if w!=u)for u in xs]
H=O/6
B=3*(r-1)*(r-2)
gr=r**3/(36*(r-1))
gz=-z**3*(z-2*r)/(36*(2*z-r)*(r-1))
xr=[Z,O,r]
xz=[Z,O,r,z]
ar=[J(p,r)for p in cards(xr)]
az=[J(p,z)+B*gz*p.get((3,),Z)for p in cards(xz)]
assert H*ar[1]==gr and H*az[1]==gz
d4r=(sum(a*(u**4)for a,u in zip(ar,xr))-r**5/5)/gr
d4z=(sum(a*(u**4)for a,u in zip(az,xz))-z**5/5)/gz
Rr=ar[-1]
Rz=(az[2]*gr+az[3]*gz)/gz
T4=d4r+(d4z-d4r)*(x-r)/(z-r)
R0=Rr+(Rz-Rr)*(x-r)/(z-r)
X=[Z,O,r,z]
ca=cards(X)
hr=lambda p:p.get((2,),Z)+3*O/2*p.get((3,),Z)
gm=lambda p:B*p.get((3,),Z)
U,V=[hr(p)for p in ca],[gm(p)for p in ca]
C4=prod(t-u for u in X)
u=hr(C4)+9*O/5
v=gm(C4)+T4
Gg=[Z,Z,gr,gz]
dot=lambda a,b:sum((a*b for a,b in zip(a,b)),Z)
a=O-H*V[1]
b=dot(V,Gg)+O/2-H*U[1]-R0
c=dot(U,Gg)
Q=a*u*u-b*u*v+c*v*v

D=r*r-4*r*z+z*z
assert 50*(z-2*r)**2*(2*z-r)*Q==9*(r-1)**2*(z-1)*(D+r*z*(r+z))**2
print("True delayed first-height repeat forces the missing separated pseudo's clock to be 1, without division by its affine coefficients.")
"""Exact delayed first-height repeat curve and actual sixth exits."""
from math import prod
from sympy import QQ, Poly, Rational
from sympy.polys.fields import field
from sympy.polys.rings import ring

F,k,y=field("k y",QQ); r=-(1-4*k+k*k)/(k*(1+k)); z=k*r; x=F.one
O,Z=F.one,F.zero
P,t=ring("t",F)
G,g=ring("g",F)
def ev(p,u):
    return sum((a*(u**j if j else O)for (j,),a in p.items()),Z)
def J(p,u):
    return sum((a*u**(j+1)/(j+1)for (j,),a in p.items()),Z)
def cards(xs):
    return [prod((t-w)/(u-w)for w in xs if w!=u)for u in xs]
H=O/6
B=3*(r-1)*(r-2)
gr=r**3/(36*(r-1))
gz=-z**3*(z-2*r)/(36*(2*z-r)*(r-1))
xr=[Z,O,r]
xz=[Z,O,r,z]
ar=[J(p,r)for p in cards(xr)]
az=[J(p,z)+B*gz*p.get((3,),Z)for p in cards(xz)]
assert H*ar[1]==gr and H*az[1]==gz
d4r=(sum(a*(u**4)for a,u in zip(ar,xr))-r**5/5)/gr
d4z=(sum(a*(u**4)for a,u in zip(az,xz))-z**5/5)/gz
Rr=ar[-1]
Rz=(az[2]*gr+az[3]*gz)/gz
T4=d4r+(d4z-d4r)*(x-r)/(z-r)
R0=Rr+(Rz-Rr)*(x-r)/(z-r)
X=[Z,O,r,z]
ca=cards(X)
hr=lambda p:p.get((2,),Z)+3*O/2*p.get((3,),Z)
gm=lambda p:B*p.get((3,),Z)
U,V=[hr(p)for p in ca],[gm(p)for p in ca]
C4=prod(t-u for u in X)
u=hr(C4)+9*O/5
v=gm(C4)+T4
Gg=[Z,Z,gr,gz]
dot=lambda a,b:sum((a*b for a,b in zip(a,b)),Z)
a=O-H*V[1]
b=dot(V,Gg)+O/2-H*U[1]-R0
c=dot(U,Gg)
Q=a*u*u-b*u*v+c*v*v

D=k*k-4*k+1
E=5*k*k-14*k+5
U0=k*k-3*k+1
kk,yy=k.as_expr(),y.as_expr()
def mod(f, mp):
    V=Poly(mp.as_expr(),kk,domain=QQ.frac_field(yy))
    N=Poly(f.numer.as_expr(),kk,domain=V.domain)
    D0=Poly(f.denom.as_expr(),kk,domain=V.domain)
    assert D0.gcd(V).degree()==0
    return (N*D0.invert(V)).rem(V).as_expr()
assert not Q
eta=-u/v
assert eta==-k*(k-2)*E/(6*(k-1)*(2*k-1)*D)
assert mod(b*b-4*a*c,U0)==0 and mod(eta,U0)==kk/3-Rational(5,6)
assert Poly(mod(a,U0),kk).gcd(Poly(U0.as_expr(),kk)).degree()==0
print("The original delayed repeat quadratic has the earned live double root at both true Lobatto embeddings.")
delta=-H
hnew=H+delta
gnew=eta*delta
A0=[J(p,O)+H*hr(p)for p in ca]
W=[aa+delta*c1+gnew*c2 for aa,c1,c2 in zip(A0,U,V)]
ss=O/2-H*U[1]+eta*(1-H*V[1])
A=[[Z],[O/2,O/2],ar,az,[W[0],W[1]-ss,W[2],W[3],ss]]
X=[Z,O,r,z,O]
T4=d4r+(d4z-d4r)*(t-r)/(z-r)
R0=Rr+(Rz-Rr)*(t-r)/(z-r)
HH=[Z,H,Z,Z,hnew]
GG=[Z,Z,gr,gz,gnew]
def d(n,i):
    return dot(A[i],[x**n if n else O for x in X])-X[i]**(n+1)/(n+1)
assert all(d(1,i)==Z and d(2,i)==HH[i] for i in range(5))
assert all(d(3,i)==3*HH[i]/2+B*GG[i] for i in range(5))
assert all(d(4,i)==9*HH[i]/5+GG[i]*ev(T4,X[i]) for i in range(5))
assert all(dot(A[i],HH)-HH[i]/2==GG[i] for i in range(5))
assert all(dot(A[i],GG)==GG[i]*ev(R0,X[i])for i in range(5))

assert mod(eta,E)==0
assert mod(J(t*C4,O),E)==Rational(1,600)
wx=[J(p,y)for p in cards([Z,O,r,z,y])]
mark=wx[2]*gr+wx[3]*gz
assert mod(240*(y-r)*(y-z)*mark+(3*k-7)*5*y**3*(y-1)**3,E)==0
for loc in (r,z):
    assert Poly(mod(J(C4,loc),E),kk).gcd(Poly(E.as_expr(),kk)).degree()==0
print("Both height-only repeat embeddings, including zero actual repeat height, have a real high axis and fail the unpadded Ag equation.")
T5=sum((value*prod((t-z0)/(x0-z0)for z0 in (r,z,O) if z0!=x0)
        for x0,value in zip((r,z,O),[(d(5,i)-2*HH[i])/GG[i]for i in (2,3,4)])),P.zero)
R1=sum((value*prod((t-z0)/(x0-z0)for z0 in (r,z,O) if z0!=x0)
        for x0,value in zip((r,z,O),[dot(A[i],[x*q for x,q in zip(X,GG)])/GG[i]for i in (2,3,4)])),P.zero)
# New h-zero row, with actual P4 and Ah used to solve and split its pooled donor geometry.
l=[J(p,y)+g*(B*p.get((3,),Z)+ev(T4,y)*p.get((4,),Z))
   for p in cards([Z,O,r,z,y])]
H5=prod(t-x0 for x0 in (Z,O,r,z,y))
eq1=J(H5,y)+g*(B*H5.get((3,),Z)+ev(T4,y)*H5.get((4,),Z)+ev(T5,y))
eq2=(1-y)*eta*(g-H*l[1])+(r-y)*gr*l[2]+(z-y)*gz*l[3]-g*(ev(R1,y)-y*ev(R0,y))
a1,b1=eq1.get((1,),Z),eq1.get((0,),Z)
a2,b2=eq2.get((1,),Z),eq2.get((0,),Z)
R=a1*b2-b1*a2

assert 60*(k-2)*(2*k-1)*E*R==D*D*y**3*(y-1)**3*(y-r)*(y-z)
def num(f):
    return Poly(f.numer.as_expr(),kk,domain=QQ).monic()
for loc,want in ((O,U0),(r,D**4),(z,D**4)):
    a,b=[J(p,loc)for p in (C4,t*C4)]
    assert num(a).gcd(num(b)).monic()==Poly(want.as_expr(),kk).monic()
rho=lambda p,loc:B*p.get((3,),Z)+ev(T4,loc)*p.get((4,),Z)+ev(T5,loc)*p.get((5,),Z)
assert num(rho(C4,Z)).gcd(num(rho(t*C4,Z))).monic()==Poly(((k-1)*(2*k-1)*D).as_expr(),kk).monic()
print("Live repeat mark: no separated sixth, co-site scalar and feature exits leave the already covered third height-site Lobatto copy.")
