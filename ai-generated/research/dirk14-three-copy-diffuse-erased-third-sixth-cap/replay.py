#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys

base = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parents[1]
pins = {
    "dirk14-three-copy-actual-grade-eight-rank": "0feca6a6f196757cf3f54fb981ffec7de7ec81ed83e4a6b11647350e90dcc957",
    "dirk14-three-copy-forced-rank-four-flags": "64a74012402be18a360475fbdc6d322d340e520834025cfabdaa74740ed6d0e3",
}
for name, want in pins.items():
    loc = base / name
    manifest = (loc / "SHA256SUMS").read_bytes()
    assert sha256(manifest).hexdigest()==want
    for line in manifest.decode().splitlines():
        h, fn = line.split(maxsplit=1)
        assert sha256((loc / fn).read_bytes()).hexdigest() == h, (name, fn)
print("Two original rooted/rank prerequisites byte-pinned.")

import sympy as S
Y,r,u,v,k=S.symbols("Y r u v k")
R=S.Rational
c=S.cancel; f=S.factor
ev=lambda p,x:c(p.subs(Y,x))
J=lambda p:S.integrate(S.expand(p),Y)
def Lfit(a,b):
 return c(sum(z*S.prod(Y-t for j,t in enumerate(a)if i!=j)/S.prod(x-t for j,t in enumerate(a)if i!=j)for i,(x,z) in enumerate(zip(a,b))))
g=r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1))
a=c((r**3/6-g)/(r-1))
b=c((r**3/3-r**2/2+g)/(r*(r-1)))
s1=-1/(r-1); sr=1/(r*(r-1))
D3=Lfit([1,r],[R(3,2),c((a+r**3*b-r**4/4)/g)])
m0=Lfit([1,r],[R(1,2),c(a/(6*g)+b)])
d=c(ev(m0,u)-s1/6-sr*g)
m1=Lfit([1,r,u],[R(1,2),c(a/(6*g)+r*b),c(s1/6+r*sr*g+u*d)])
D4=Lfit([1,r,u],[R(9,5),c((a+r**4*b-r**5/5)/g),1+r+r*r])
assert ev(D3,u)==1+r
F3=Y*(Y-1)*(Y-r);F4=F3*(Y-v)
def Sco(p):
 p=S.Poly(p,Y)
 return p.nth(2)+D3*p.nth(3)+D4*p.nth(4)
Fp0=ev(Sco(F4),v);Fp1=ev(J(F4),v)

A4=r*r-4*r+1
K4=5*r*r-14*r+5
Ur=r*r-3*r+1
E4=(4*r*r-13*r+4)*v+r*r+r
assert c(D3-(R(3,2)+(2*r-1)*(Y-1)/(2*(u-1))))==0
assert c(Fp0-(u-v)*E4/(10*(r-2)*(u-1)))==0
assert c(Fp1-v**3*(5*r*v-10*r-3*v*v+5*v)/60)==0
a_v=c((ev(J(F3),v)+k*ev(Sco(F3),v))/ev(F3,v))
p=Lfit([0,1,r],[S.Integer(0),(1-u)/6,(r-u)*g])
debt=c(ev(J(p),v)+k*ev(Sco(p),v)+a_v*((v-u)*k-ev(p,v))-k*ev(m1-u*m0,v))
coeff = S.Poly(debt,k)
b2,b1,b0 = [coeff.nth(i) for i in (2,1,0)]
assert c(b2-(v-u)**2*(2*r-1)/(2*(u-1)*F3.subs(Y,v)))==0
assert c(b2*Fp1**2-b1*Fp1*Fp0+b0*Fp0**2
         -v**3*(v-r)*(v-1)*(u-v)**2*(A4*v+r*r+r)**2/(200*(2*r-1)*(r-2)**2*(u-1)))==0
vv=c(-r*(r+1)/A4)
hh=c((-Fp1/Fp0).subs(v,vv))
assert c(hh-r**3*(r-2)*(r+1)**2*(u-1)*K4/(6*A4**4*(u-vv)))==0
assert c(E4.subs(v,vv)+3*r*(r+1)*Ur/A4)==0
assert S.rem(S.fraction(c(vv-(r+1)))[0],Ur,r)==0
assert S.rem(K4-r,Ur,r)==0
assert S.gcd(K4,Ur)==1
mp=c((ev(J(Y*p),v)-v*ev(J(p),v)).subs(v,vv))
assert c(mp+r**4*(r+1)**4*(u-1)*Ur/(24*(2*r-1)*A4**4))==0

def red(a):
    n,d=S.fraction(c(a))
    return c(S.rem(n,Ur,r)*S.invert(S.rem(d,Ur,r),Ur,r))
root=red(hh)
x2,x1,x0=[red(z.subs(v,r+1)) for z in (b2,b1,b0)]
assert red(x1+2*x2*root)==red(x0-x2*root**2)==0
assert red(b2.subs(v,r+1)-(r+1-u)**2*(2*r-1)/(2*(u-1)*r*(r+1)))==0
print("Fourth contact: original undivided square, sole scalar polar with the same canceled height, and zero height excluded.")

from sympy.polys.fields import field
K,r,u,z=field("r,u,z",S.QQ)
zero,one=K.zero,K.one
def add(A,B):
 return [(A[i]if i<len(A)else zero)+(B[i]if i<len(B)else zero) for i in range(max(len(A),len(B)))]
def sc(A,s):return [a*s for a in A]
def sub(A,B):return add(A,sc(B,-one))
def mu(A,B):
 R=[zero]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):R[i+j]+=a*b
 return R
def val(A,z):
 out=zero
 for a in reversed(A):out=out*z+a
 return out
def J(A):return [zero]+[a/(i+1)for i,a in enumerate(A)]
def h(xs):
 R=[one]
 for a in xs:R=mu(R,[-a,one])
 return R
def fit(xs,vs):
 R=[zero]
 for i,a in enumerate(xs):
  p=h(xs[:i]+xs[i+1:])
  R=add(R,sc(p,vs[i]/val(p,a)))
 return R
def pow_rows(xs,mo):
 vs=[]
 for i,a in enumerate(xs):
  p=h(xs[:i]+xs[i+1:])
  vs.append(sum((c*m for c,m in zip(p,mo)),zero)/val(p,a))
 return vs
v=-r*(r+1)/(r*r-4*r+1)
t=r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1))
g=[zero,one/6,t,None,None]
a=(r**3/6-t)/(r-1);b=(r**3/3-r*r/2+t)/(r*(r-1))
D3=fit([one,r],[3*one/2,(a+b*r**3-r**4/4)/t])
m0=fit([one,r],[one/2,a/(6*t)+b])
assert val(D3,u)==1+r
D4=fit([one,r,u],[9*one/5,(a+b*r**4-r**5/5)/t,1+r+r*r])
su1=-1/(r-1);sr=1/(r*(r-1))
du=val(m0,u)-su1/6-sr*t
m1=fit([one,r,u],[one/2,a/(6*t)+r*b,su1/6+r*sr*t+u*du])
F=h([zero,one,r,v])
def Sc(f,Ds):
 R=[zero]
 for a,D in zip(f,[[],[],[one],*Ds]):
  R=add(R,sc(D,a))
 return R
k=-val(J(F),v)/val(Sc(F,[D3,D4]),v)
assert k!=0
xs=[zero,one,r,v]
row4=pow_rows(xs,[v,v*v/2,v**3/3+k,v**4/4+k*val(D3,v)])
w4=k*val(m0,v)-row4[1]/6-row4[2]*t-row4[3]*k
assert row4[1]/6+row4[2]*r*t+row4[3]*v*k+w4*u==k*val(m1,v)
def mom(row,x,j):
 return sum((a*b**j for a,b in zip(row,x)),zero)
D5=fit([one,r,u,v],[2*one,(a+b*r**5-r**6/6)/t,1+r+r*r+r**3,(mom(row4,xs,5)-v**6/6)/k])
m2=fit([one,r,u,v],[one/2,a/(6*t)+r*r*b,su1/6+r*r*sr*t+u*u*du,
                       (row4[1]/6+row4[2]*r*r*t+row4[3]*v*v*k+w4*u*u)/k])

A4=r*r-4*r+1
K4=5*r*r-14*r+5
assert k==r**3*(r-2)*(r+1)**2*(u-1)*K4/(6*A4**4*(u-v))
F5=mu([-z,one],F)
J1=val(J(F5),z)
T1=val(Sc(F5,[D3,D4,D5]),z)
p=fit(xs,[zero,(1-u)/6,(r-u)*t,(v-u)*k])
pd=mu([-z,one],p)
J2=val(J(pd),z)
T2=val(Sc(pd,[D3,D4,D5]),z)
marked=val(m2,z)-(u+z)*val(m1,z)+u*z*val(m0,z)
D=J1*(marked-T2)+J2*T1
assert D==(z-u)*z**3*(z-r)*(z-1)*(A4*z+r*r+r)**3/(60*(2*r-1)*(r-2)*A4*K4)
print("Sixth contact: original two-by-two raw determinant has only physical clock collisions, with no scalar pivot division.")
