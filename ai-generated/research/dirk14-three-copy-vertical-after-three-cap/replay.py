#!/usr/bin/env python3
import sympy as S

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def Psum(a,b):
    m=max(len(a),len(b))
    return [(a[k]if k<len(a)else 0)+(b[k]if k<len(b)else 0)for k in range(m)]
def Pscale(a,c):
    return [v*c for v in a]
def Ptimes(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]+=x*y
    return z
def Pvalue(p,x):
    v=0
    for q in reversed(p):
        v=v*x+q
    return v
def Pprim(p):
    return [0]+[v/(j+1)for j,v in enumerate(p)]
def Pcoeff(p,Y):
    p=S.Poly(p,Y)
    return list(reversed(p.all_coeffs()))
def Pdot(ps,cs):
    out=[0]
    for p,c in zip(ps,cs):
        out=Psum(out,Pscale(p,c))
    return out

def PGprod(p):
    out=[1]
    for z in p:out=Ptimes(out,z)
    return out
def bh(xs,one=None):
    if one is None:one=1+sum((z*0 for z in xs),0)
    return PGprod([-v,one]for v in xs)
def QL(xs):
    return [Pscale(r,1/Pvalue(r,x))for i,x in enumerate(xs)
        for r in [bh([z for j,z in enumerate(xs)if j!=i])]]


def pshift(p,k):
    return [0]*k+p
def psub(p,q):
    return Psum(p,Pscale(q,-1))

from sympy.polys.fields import field
K,r,u=field("r u",S.QQ)
O=K(1);Z=K(0)
z=-r*u*(r+u)/(r*r-4*r*u+u*u)
la=3*(r-1)*(r-2)
hr=r**3/(36*(r-1));hu=u**3*(2*r-u)/(36*(r-1)*(2*u-r))
D=r*r*u+4*r*r*z+r*u*u-13*r*u*z+4*u*u*z
hz=-z**3*(2*r-u)*(10*r*u-5*r*z-5*u*z+3*z*z)/(36*(r-1)*D)
F=bh([Z,r,u,z])
def lead(p):
 while not p[-1] and len(p)>1:p=p[:-1]
 return p
def cut(p,d):
  p=lead(list(p));d=lead(list(d));q=[Z]*(len(p)-len(d)+1)
  assert d[-1]==O
  for i in range(len(q)-1,-1,-1):
   c=p[i+len(d)-1];q[i]=c
   for j,y in enumerate(d):p[i+j]-=c*y
  return lead(q),lead(p)
def fit(xs,vs):return Pdot(QL(xs),vs)
def row(xs,ms):return [dot(p,ms)/x for p,x in zip(QL(xs),xs)]
R0=[6*hr,r/2-6*hr/r]
R1=row([O,r,u],[u**2/2,u**3/3,u**4/4+la*hu])
assert R1[0]==6*hu
P=fit([r,u],[(dot(R0,[O,r**4])-r**5/5)/hr,(dot(R1,[O,r**4,u**4])-u**5/5)/hu])
Q=fit([r,u],[R0[1],(R1[1]*hr+R1[2]*hu)/hu])
R2=row([O,r,u,z],[z**2/2,z**3/3,z**4/4+la*hz,z**5/5+Pvalue(P,z)*hz])
assert R2[0]==6*hz
assert dot(R2[1:],[hr,hu,hz])==hz*Pvalue(Q,z)
C=fit([r,u,z],[(dot(R0,[O,r**5])-r**6/6)/hr,(dot(R1,[O,r**5,u**5])-u**6/6)/hu,(dot(R2,[O,r**5,u**5,z**5])-z**6/6)/hz])
R=fit([r,u,z],[R0[1]*r,(R1[1]*hr*r+R1[2]*hu*u)/hu,dot(R2[1:],[hr*r,hu*u,hz*z])/hz])

pol=fit([Z,r,u,z],[Z,hr,hu,hz])
phi=[Z,O]
gg=[-O,O]
def T(p):
 return Pdot([[Z],[Z],[Z],[la],P,C],p)
W=psub(psub(pshift(T(F),1),T(pshift(F,1))),Pscale(gg,6*Pvalue(F,O)))
N=Pscale(Pprim(Pprim(F)),-1)
V=Psum(psub(psub(T(pshift(pol,1)),pshift(T(pol),1)),R),Psum(Pscale(gg,6*Pvalue(pol,O)),pshift(Q,1)))
G1=psub(Ptimes(N,V),Ptimes(Pprim(Pprim(pol)),W))


def gT(f):
    return dot([Z,Z,O,3*O/2,9*O/5,2*O],f)
F5=Ptimes([-O,O],F)
a0=gT(F5);b0=Pvalue(T(F5),O)
a1=gT(Ptimes([-O,O],pol));b1=Pvalue(V,O)
D= r*r-4*r*u+u*u
E=r*u*(r+u)+D
assert a0*b1-a1*b0==(r-1)*(u-1)*E**3/(10*(r-2*u)*(2*r-u)*D*(5*r*r-14*r*u+5*u*u))
print("Original same-clock scalar/marked determinant is the live separated cube.")
