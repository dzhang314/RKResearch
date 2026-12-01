"""Exact final separate and repeated clocks on the one-height rank-three decoder."""
from math import prod
from sympy import QQ, Poly, Rational, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring

F,r,z,x=field("r z x",QQ)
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
vals=[J(p,x)+g*(B*p.get((3,),Z)+T4*p.get((4,),Z))for p in cards([Z,O,r,z,x])]
eq1=g-H*vals[1]
eq2=vals[2]*gr+vals[3]*gz+vals[4]*g-g*R0
l,n=eq1.get((1,),Z),eq1.get((0,),Z)
a,b,c=[eq2.get((k,),Z)for k in (2,1,0)]
res=a*n*n-b*n*l+c*l*l

D=r*r-4*r*z+z*z
assert 1200*(z-2*r)**2*(2*z-r)*(r-1)*(x-1)**2*(z-1)**2*res==-x**3*(x-r)*(x-z)*(D*x+r*z*(r+z))**2
print("Actual separated fifth requires the quadratic-shape clock, using the original undivided Ag and Ah equations.")

def fixture(F,r,z):
    O,Z=F.one,F.zero
    P,t=ring("t",F)
    def ev(p,u):
        return sum((a*(u**j if j else O)for (j,),a in p.items()),Z)
    def J(p,u):
        return sum((a*u**(j+1)/(j+1)for (j,),a in p.items()),Z)
    def ip(xs,ys):
        return sum((a*prod((t-w)/(u-w)for w in xs if w!=u)for u,a in zip(xs,ys)),P.zero)
    def cards(xs):
        return [prod((t-w)/(u-w)for w in xs if w!=u)for u in xs]
    H=O/6
    B=3*(r-1)*(r-2)
    gr=r**3/(36*(r-1))
    gz=-z**3*(z-2*r)/(36*(2*z-r)*(r-1))
    D=r*r-4*r*z+z*z
    v=-r*z*(r+z)/D
    X=[Z,O,r,z,v]
    hv=[Z,H,Z,Z,Z]
    A=[[Z],[O/2,O/2],[J(p,r)for p in cards(X[:3])],
       [J(p,z)+B*gz*p.get((3,),Z)for p in cards(X[:4])]]
    G=[Z,Z,gr,gz]
    def dot(u,v):
        return sum((a*b for a,b in zip(u,v)),Z)
    def mono(j):
        return [x**j if j else O for x in X]
    def d(j,i):
        return dot(A[i],mono(j))-X[i]**(j+1)/(j+1)
    T4=ip([r,z],[d(4,i)/G[i]for i in (2,3)])
    R0=ip([r,z],[dot(A[i],G)/G[i]for i in (2,3)])
    ca=cards(X)
    co5=[B*p.get((3,),Z)+ev(T4,v)*p.get((4,),Z)for p in ca]
    cv=[J(p,v)for p in ca]
    l=O-H*co5[1]
    gv=H*cv[1]/l
    A.append([u+gv*y for u,y in zip(cv,co5)])
    G.append(gv)
    assert d(4,4)==gv*ev(T4,v) and dot(A[4],G)==gv*ev(R0,v)
    assert dot(A[4],hv)==gv
    return locals()

F,r,z,y=field("r z y",QQ)
m=fixture(F,r,z)
globals().update(m)
E=5*r*r-14*r*z+5*z*z
S=D+r*z*(r+z)
U0=r*r-3*r*z+z*z
assert 10*(z-2*r)*(z-1)*S*l==3*r*z*(r+z)*U0
assert 36*(r-1)*D**4*gv==r**3*z**3*(z-2*r)*(r+z)**2*E
F5=ip(X[2:], [d(5,i)/G[i]for i in range(2,5)])
R1=ip(X[2:], [dot(A[i],[a*b for a,b in zip(X,G)])/G[i]for i in range(2,5)])
U=[p.get((2,),Z)+O*3/2*p.get((3,),Z)+O*9/5*p.get((4,),Z)for p in ca]
V=[B*p.get((3,),Z)+ev(T4,O)*p.get((4,),Z)for p in ca]
C1=dot(U,mono(5))-2
C2=dot(V,mono(5))-ev(F5,O)
mg=[(x-1)*g for x,g in zip(X,G)]
E1=dot(U,mg)
E2=dot(V,mg)-ev(R1,O)+ev(R0,O)
F0=dot(U,G)
F1=dot(V,G)+O/2-H*U[1]-ev(R0,O)
F2=O-H*V[1]
# C1 delta+C2 g and E1 delta+E2 g are true independent high actions.
# Remaining actual Ag comparison is homogeneous after multiplying by delta.
det=C1*E2-C2*E1
sq=F2*C1*C1-F1*C1*C2+F0*C2*C2
L,g=ring("g",F)
cb=cards(X+[y])
q=lambda p:B*p.get((3,),Z)+ev(T4,y)*p.get((4,),Z)+ev(F5,y)*p.get((5,),Z)
w=[J(p,y)+g*q(p)for p in cb]
a=g-H*w[1]
b=sum(((u-y)*m*p for u,m,p in zip(X,G,w)),L.zero)-g*(ev(R1,y)-y*ev(R0,y))
l1,n1=a.get((1,),Z),a.get((0,),Z)
l2,n2=b.get((1,),Z),b.get((0,),Z)
C=l1*n2-l2*n1

assert 10*(z-2*r)*(2*z-r)*E*det==-(r-1)*(z-1)*D**2*(1-v)**3
assert 360*(z-2*r)*(2*z-r)*(r-1)*(y-1)*(z-1)*E*S*C==y**3*(y-r)*(y-z)*(D*y+r*z*(r+z))**3
print("Live third pseudo: all separated sixth equations and the actual h-label repeat determinant have only original collision factors.")
rr,zz=r.as_expr(),z.as_expr()
kap=symbols("k")
def mon(f):
    return Poly(f,rr,zz,domain=QQ).monic()
def gates(loc):
    co=[B*p.get((3,),Z)+ev(T4,loc)*p.get((4,),Z)for p in ca]
    return O-H*co[1],dot(co,mono(5))-ev(F5,loc)
hr,cr=gates(r)
hz,cz=gates(z)
ho,co=gates(Z)
assert (gates(v)[0]-l)==Z
Pr=-rr**3+4*rr*rr*zz-6*rr*zz*zz+5*zz**3
Pz=-5*rr**3+6*rr*rr*zz-4*rr*zz*zz+zz**3
assert mon(hr.numer.as_expr())==mon(rr*Pr)
assert mon(hz.numer.as_expr())==mon(zz*(2*zz-rr)*Pz)
P0=3*rr*rr-7*rr*zz+3*zz*zz
assert mon(ho.numer.as_expr())==mon(rr*zz*(rr+zz)*P0)
Ar=5*kap**3-6*kap*kap+4*kap-1
Az=kap**3-4*kap*kap+6*kap-5
P0k=3*kap*kap-7*kap+3
for cc,b0,target in (
    (cr,Ar,-2*(rr-1)*rr**5*kap**3),
    (cz,Az,2*(rr-1)*rr**6*kap**2*(2*kap-1)),
    (co,P0k,-(rr-1)*rr**8*(217*kap-120)),
):
    mod=Poly(b0,kap,domain=QQ.frac_field(rr))
    reduce=lambda v:Poly(v,kap,domain=mod.domain).rem(mod).as_expr()
    f=reduce(cc.numer.as_expr().subs(zz,kap*rr))
    a=reduce(target)
    assert Poly(f,rr,kap).monic()==Poly(a,rr,kap).monic()
assert Poly(217*kap-120,kap).gcd(Poly(P0k,kap)).degree()==0
print("Original co-site pseudo and origin first two gates close; only the last-pseudo U polar remains.")
F,r,k,y=field("r k y",QQ)
z=k*r
globals().update(fixture(F,r,z))
E=5*k*k-14*k+5
kk,rr,yy=k.as_expr(),r.as_expr(),y.as_expr()
pE=Poly(E.as_expr(),kk,domain=QQ.frac_field(rr,yy))
def rem(f):
 n,g=f.numer.as_expr(),f.denom.as_expr()
 N,Q=[Poly(x,kk,domain=pE.domain)for x in (n,g)]
 assert Q.gcd(pE).degree()==0
 return (N*Q.invert(pE)).rem(pE).as_expr()

assert rem(gv)==0
ea=dot(A[4],[x*g for x,g in zip(X,G)])
assert rem(972*(r-1)*ea+r**5*(31*k-20))==0
assert Poly(31*kk-20,kk).gcd(Poly(E.as_expr(),kk)).degree()==0
q0,qr,qz,qv,qy=[J(p,y)for p in cards([Z,r,z,v,y])]
ag=qr*gr+qz*gz
assert rem(21600*(y-r)*(y-z)*(r-1)*ag-(225*k-495)*y**3*(y-v)**3)==0
Up=[p.get((2,),Z)+O*3/2*p.get((3,),Z)+O*9/5*p.get((4,),Z)for p in ca]
assert rem(3600*(r-1)**2*(1-z)*dot(Up,G)-(225*k-495)*(1-v)**3)==0
assert Poly(225*kk-495,kk).gcd(Poly(E.as_expr(),kk)).degree()==0
A0=Poly(E.as_expr(),kk)
assert all(A0.gcd(Poly(p,kk)).degree()==0 for p in (5*kk**3-6*kk**2+4*kk-1,kk**3-4*kk**2+6*kk-5))
print("Both actual third-pseudo high-only embeddings: exact live size-seven axis and raw nonpolar Ag obstruction for separated and h-label sixths.")
