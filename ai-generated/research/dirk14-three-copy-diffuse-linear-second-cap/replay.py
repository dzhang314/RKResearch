#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys

base=Path(sys.argv[1]).resolve()if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
leaf=base/"dirk14-three-copy-diffuse-erased-third-sixth-cap"
manifest=(leaf/"SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest()=="8318d9ec63825ddad743b1cfce4bc51d474e67d277348b7378dbf29702c8c855"
for ln in manifest.decode().splitlines():
    dig,name=ln.split(maxsplit=1)
    assert sha256((leaf/name).read_bytes()).hexdigest()==dig

import sympy as S
from sympy.polys.fields import field
K,r,u,z=field("r,u,z",S.QQ)
Z,O=K.zero,K.one
R=lambda a,b=1:K(a)/b
def add(A,B):
 return [(A[i] if i<len(A)else Z)+(B[i]if i<len(B)else Z)for i in range(max(len(A),len(B)))]
def sc(A,c):return [a*c for a in A]
def sub(A,B):return add(A,sc(B,-O))
def mul(A,B):
 T=[Z]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):T[i+j]+=a*b
 return T
def val(p,x):
 a=Z
 for c in reversed(p):a=a*x+c
 return a
def J(p):return [Z]+[a/(i+1)for i,a in enumerate(p)]
def hull(xs):
 T=[O]
 for x in xs:T=mul(T,[-x,O])
 return T
def lit(xs,vs):
 T=[Z]
 for i,(x,y) in enumerate(zip(xs,vs)):
  p=hull(xs[:i]+xs[i+1:])
  T=add(T,sc(p,y/val(p,x)))
 return T
def taps(xs,vs):
 T=[]
 for i,x in enumerate(xs):
  p=hull(xs[:i]+xs[i+1:])
  T.append(sum((x*y for x,y in zip(p,vs)),Z)/val(p,x))
 return T
def dot(xs,ys):return sum((a*b for a,b in zip(xs,ys)),Z)

t=r/6
B=r*r-r+1
d3=add([R(3,2)],sc([-O,O],B/2))
m0=[Z,O/2]
F3=hull([Z,O,r])
uD=B*u-r*r-r
gu=u**3*(3*u-2*(1+r))/(6*uD)
delta=gu-u/6
assert delta==u*(u-1)*(u-r)*(3*u+r+1)/(6*uD)
a=(r**3/6-t)/(r-1); b=(r**3/3-r*r/2+t)/(r*(r-1))
Tu2=(gu-u**3/6)/(r*(r-1))
Tu1=-r*Tu2
T0=[r-a-b,a,b]
T1=[u/2-Tu1-Tu2,Tu1,Tu2,u/2]
d4=lit([O,r,u],[R(9,5),(a+b*r**4-r**5/5)/t,(Tu1+Tu2*r**4+u**5/2-u**5/5)/gu])
m1=lit([O,r,u],[O/2,r*r/3+O/6,u*u/3+O/6+u*u*delta/(6*gu)])
F4=mul([-u,O],F3)
p=add([Z,O/6],sc(F3,(3*u+r+1)/(6*uD)))
assert val(p,u)==gu
def SC(A):
 T=[Z]
 for a,d in zip(A,[[],[],[O],d3,d4]):T=add(T,sc(d,a))
 return T
fv=mul([-z,O],p)
J0=val(J(fv),z)
S0=val(SC(fv),z)-val(m1,z)+z*val(m0,z)

r0,u0,z0,kk=S.symbols("r u z k")
C=(r*r*u+r*r-3*r*u*u+5*r*u+r-3*u*u+u)
Lz=r*u+r*z-3*u*z+u+z
W=2*r-3*u+2
Q0=5*r-9*u+5
F4v=val(F4,z)
T4=val(SC(F4),z)
JV=val(J(F4),z)
def marked(k):
    av=(JV+k*T4)/F4v
    return val(J(p),z)+k*val(SC(p),z)+av*(k-val(p,z))-k*val(m0,z)
b0=marked(Z)
b1=(marked(O)-marked(-O))/2
b2=(marked(O)+marked(-O))/2-b0
assert b2==T4/F4v
pref=z**3*(z-r)*(r+1)**3*(z-u)*(z-1)*(r+3*u+1)
assert b2*J0**2-b1*J0*S0+b0*S0**2==pref*Lz**2/(7200*W**2*uD**2)
V=u*(r+1)/(3*u-r-1)
def at(a,point):
    return K.from_expr(S.cancel(a.as_expr().subs(z0,point.as_expr())))
assert at(J0,V)==u**4*(r+1)**5*(r-2*u+1)*Q0/(120*(r-3*u+1)**5*uD)
assert at(S0,V)==-u*(r+1)**3*(r-2*u+1)*C/(20*(r-3*u+1)**2*W*uD)
small={u0:(r0+1)/2,z0:r0+1}
polar=lambda a:S.cancel(a.as_expr().subs(small,simultaneous=True))
assert S.cancel(polar(b0)+kk*polar(b1)+kk**2*polar(b2)
    -(-6*kk*(r0*r0-8*r0+1)+(r0+1)**3)**2/(360*r0*(r0+1)**2))==0
assert S.cancel(C.as_expr().subs(u0,(r0+1)/2)+(r0+1)*(r0*r0-8*r0+1)/4)==0
assert S.cancel(C.as_expr().subs(u0,5*(r0+1)/9)+2*(r0-5)*(r0+1)*(5*r0-1)/27)==0
print("All fourth contacts: original undivided square, exact live polar, and distinct erased divisor guards.")

gv=u**3*(r+1)**2*W*Q0/(6*(r-3*u+1)**3*C)
assert gv==-at(J0,V)/at(S0,V)
assert S.cancel(gv.as_expr().subs(u0,(r0+1)/2)-(r0+1)**3/(6*(r0*r0-8*r0+1)))==0
live=[Z,O,r,u,V]
gs=[Z,O/6,t,gu,gv]
rowV=taps(live,[V,V*V/2,V**3/3+gv,V**4/4+gv*val(d3,V),V**5/5+gv*val(d4,V)])
assert dot(rowV,gs)==gv*val(m0,V)
assert dot(rowV,[x*g for x,g in zip(live,gs)])==gv*val(m1,V)
def fit5(a,b):
    return lit(live[1:],[2*O,(dot(T0,[x**5 for x in live])-r**6/6)/t,
                  (dot(T1,[x**5 for x in live])-u**6/6)/gu,a]), \
           lit(live[1:],[O/2,dot(T0,[x*x*g for x,g in zip(live,gs)])/t,
                  dot(T1,[x*x*g for x,g in zip(live,gs)])/gu,b])
def SS(A,d5):
    T=[Z]
    for a,d in zip(A,[[],[],[O],d3,d4,d5]):T=add(T,sc(d,a))
    return T
D5,M2=fit5((dot(rowV,[x**5 for x in live])-V**6/6)/gv,
               dot(rowV,[x*x*g for x,g in zip(live,gs)])/gv)
P=lit(live,gs);Q=lit(live,[x*g for x,g in zip(live,gs)])
a=mul([-z,O],P); b=mul([-z,O],Q)
jj0,jj1=val(J(a),z),val(J(b),z)
TT0=val(SS(a,D5),z)-val(m1,z)+z*val(m0,z)
TT1=val(SS(b,D5),z)-val(M2,z)+z*val(m1,z)
D=jj0*TT1-jj1*TT0
H=z**3*(z-r)*(z-u)*(z-1)*Lz**3
assert D==-H*(r+1)*(r+3*u+1)/(360*W*Q0*uD*C)
print("Live fourth: same raw two-by-two sixth determinant excludes every separated receiver irrespective of its weight.")

# Erased v: use actual earlier weighted taps normalized by G_v and its self.
slist=live[:4]
sgs=gs[:4]
tv=taps(slist,[Z,Z,O,val(d3,V)])
selfV=val(m0,V)-dot(tv,sgs)
D5,M2=fit5(dot(tv,[x**5 for x in slist]),
               dot(tv,[x*x*g for x,g in zip(slist,sgs)])+V*V*selfV)
P=lit(slist,[(x-V)*g for x,g in zip(slist,sgs)])
a=mul([-z,O],F4);b=mul([-z,O],P)
jj0,jj1=val(J(a),z),val(J(b),z)
TT0=val(SS(a,D5),z)
TT1=val(SS(b,D5),z)-val(M2,z)+(V+z)*val(m1,z)-V*z*val(m0,z)
D=jj0*TT1-jj1*TT0
target=-H*val(F4,V)*(r-3*u+1)**3*(r+3*u+1)/(60*u**3*(r+1)*W**2*Q0**2*uD)
# A polynomial congruence only, so specialization never uses spurious r=2 or 1/2 poles.
poly=(D-target).as_expr().as_numer_denom()[0]
assert S.rem(poly,C.as_expr(),u0)==0
print("Erased fourth: original raw sixth determinant modulo C=0 uses only previously guarded physical factors.")
