import sympy as S
x,t,y=S.symbols("x t y")
Q=S.Rational
P=[0,1,t,y]
L=[S.prod((x-b)/(a-b)for b in P if b!=a)for a in P]
C=[S.Poly(l,x).nth(3)for l in L]
B=[S.Poly(l,x).nth(2)for l in L]
J=lambda p,u:S.Poly(p,x).integrate().eval(u)
h1=Q(1,6);g1=Q(1,12)
gq=t**3/(36*(t-1))
de=3*(t-1)*(t-2)
be=Q(3,2)-de/2
gy=S.factor(h1*J(L[1],y)/(1-de*h1*C[1]))
my=[S.factor(J(l,y)+de*gy*c)for l,c in zip(L,C)]
Aqp=t**3/(6*(t-1));Aqq=t*(2*t-3)/(6*(t-1))
E4=x*(x-1)*(x-t)*(x-y)
L4q=S.factor((Aqp+Aqq*t**4-t**5/5)/gq)
L4y=S.factor((1+t+y)*de-J(E4,y)/gy)
Lgq=Q(1,2)+Aqq
Lgy=S.factor((my[1]*g1+my[2]*gq+my[3]*gy)/gy)
d4p=S.factor(L4q+(L4y-L4q)*(1-t)/(y-t))
dgp=S.factor(Lgq+(Lgy-Lgq)*(1-t)/(y-t))
gaps=S.factor(d4p-(1+t+y)*de)
k=S.factor(Q(1,2)+(Q(3,2)*(1+t+y)-(t+y+t*y)-Q(9,5))/gaps)
ms=[S.factor(b+(be+de*k)*c)for b,c in zip(B,C)]
self0=S.factor(k-h1*ms[1])
mg=S.factor(ms[1]*g1+ms[2]*gq+ms[3]*gy+self0*k-Q(1,4)-dgp*(k-Q(1,2)))

Kp=t*t*y+4*t*t+t*y*y-13*t*y+4*y*y
Np=t*t*y+t*t+t*y*y-4*t*y+y*y
assert S.cancel(gaps-3*(t-1)*Kp/(5*(y-2*t)))==0
assert S.cancel(mg-(y-1)*Np**2/(2*(2*y-t)*Kp**2))==0
print("Exact marked square after two distinct shared proper rows and the first unequal triple return.")
w=S.Symbol("w")
a4=S.factor(L4q+(L4y-L4q)*(w-t)/(y-t))
ag=S.factor(Lgq+(Lgy-Lgq)*(w-t)/(y-t))
PP=[0,1,t,y,w]
L2=[S.prod((x-b)/(a-b)for b in PP if b!=a)for a in PP]
Cd=[S.Poly(l,x).nth(3)for l in L2]
Ce=[S.Poly(l,x).nth(4)for l in L2]
den=S.factor(1-h1*(de*Cd[1]+a4*Ce[1]))
gw=S.factor(h1*J(L2[1],w)/den)
m2=[S.factor(J(l,w)+gw*(de*c+a4*d))for l,c,d in zip(L2,Cd,Ce)]
mg3=S.factor(m2[1]*g1+m2[2]*gq+m2[3]*gy+m2[4]*gw-ag*gw)

K3=4*t*t*w+t*t*y-13*t*w*y+t*y*y+4*w*y*y
N3=t*t*w+t*t*y-4*t*w*y+t*y*y+w*y*y
assert S.cancel(den-K3/(10*(y-2*t)*(w-1)*(y-1)))==0
assert S.cancel(mg3+w**3*(t-w)*(y-w)*N3**2/(12*(2*y-t)*(t-1)*K3**2))==0
print("Exact marked square for the third distinct shared proper row before an unequal triple return.")

from itertools import combinations,permutations
from flint import nmod_poly as P
from math import prod
p=1237
R=[184,435,507,731,803,1054]
assert S.isprime(p) and len(set(R))==6 and not set(R)&{0,1}
Jac=S.Poly(S.jacobi(6,1,1,2*x-1),x).monic()
assert all(int(c.q)%p!=0 for c in Jac.all_coeffs())
Zp=P([0,1],p)
assert P([int(c.p)*pow(int(c.q),-1,p)%p
          for c in reversed(Jac.all_coeffs())],p)==prod(Zp-r for r in R)
n=m=h=0
for a,b,c in permutations(R,3):
    t0=b*pow(a,-1,p)%p
    y0=c*pow(a,-1,p)%p
    assert (t0-2)*(2*t0-1)*(2*t0-y0)*(2*y0-t0)%p!=0
    assert (t0*t0*y0+4*t0*t0+t0*y0*y0-13*t0*y0+4*y0*y0)%p!=0
    assert (t0*t0*y0+t0*t0+t0*y0*y0-4*t0*y0+y0*y0)%p!=0
    n+=1
for a,b,c,d in permutations(R,4):
    t0=b*pow(a,-1,p)%p
    y0=c*pow(a,-1,p)%p
    w0=d*pow(a,-1,p)%p
    assert (4*t0*t0*w0+t0*t0*y0-13*t0*w0*y0+t0*y0*y0+4*w0*y0*y0)%p!=0
    assert (t0*t0*w0+t0*t0*y0-4*t0*w0*y0+t0*y0*y0+w0*y0*y0)%p!=0
    m+=1
for r in R:
    for a,b in combinations([x for x in R if x!=r],2):
        P4=Zp*(Zp-r)*(Zp-a)*(Zp-b)
        P4r=sum(int(d)*pow(r,j+1,p)*pow(j+1,-1,p)for j,d in enumerate(P4.coeffs()))%p
        assert P4r!=0
        h+=1
assert (n,m,h)==(120,360,60)
print("Every applicable ordered Lobatto triple, quadruple, and short pure hull is strictly guarded by the exact split test.")
