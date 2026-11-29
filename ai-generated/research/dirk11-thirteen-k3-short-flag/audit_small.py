"""Exact symbolic checkpoints used in the D360 non-Lean proof."""
from fractions import Fraction as Q
from math import prod
from sympy import QQ, symbols, fraction, cancel, Poly
from sympy.polys.rings import ring

# The nodal polynomial proof uses only these rational integrals.
for family, cs in ((4,[1,-14,56,-84,42]),(5,[-1,20,-120,300,-330,132])):
    for k in range(family):
        assert sum(c*(Q(1,j+k+2)-Q(1,j+k+3)) for j,c in enumerate(cs)) == 0
for k in (0,1):
    assert 10*Q(1,k+4)-12*Q(1,k+3)+3*Q(1,k+2)==0
j4=[1,-14,56,-84,42]
squared=sum(Q(a*b,42**2)*(Q(1,i+j+2)-Q(1,i+j+3))
            for i,a in enumerate(j4) for j,b in enumerate(j4))
assert squared==Q(1,582120) and 12*Q(42,132)*squared==Q(1,152460)
print("Jacobi and anchored Radau orthogonality; squared norm 1/582120")

x=symbols("x")
y=QQ.to_sympy(QQ(6,5))-x
def rat(n,d): return QQ.to_sympy(QQ(n,d))
def check_rad(z):
    p=Poly(10*x*x-12*x+3,x,domain=QQ)
    n,d=fraction(cancel(z))
    assert Poly(d,x,domain=QQ).gcd(p).degree()==0
    assert not Poly(n,x,domain=QQ).rem(p)
def na(x,y): return (rat(1,3)-y/2)/(x*(x-y))
nx,ny=na(x,y),na(y,x)
for k in range(5):
    check_rad(nx*x**k+ny*y**k+(rat(1,9) if k==0 else 0)-rat(1,k+1))
rho=-ny/nx
lam=-y**3/(6*(1-y))
dy=y/2+y**2/(6*(1-y))
dx=1-x
axy=(x*x/2-dx*x)/y+rho*y*y/(6*(1-y))
for m in (2,3,4):
    ey=m*(lam+dy*y**(m-1))-y**m
    ex=m*(rho*lam+axy*y**(m-1)+dx*x**(m-1))-x**m
    if m<=3: check_rad(ey);check_rad(ex)
    else: check_rad(ex-rho*ey)
print("Two Radau rows: five pure quadratures, both E2/E3, E4(x)=rho E4(y)")

# Rational identities prior to adjoining the old roots. The conditional
# cubic is linear in s1 with coefficient p(p+6), a unit on this branch.
K=QQ.frac_field("p","s0","s2","r")
p,s0,s2,r=K.gens
poly,X=ring("X",K)
s1=((3*s2+s0)*p*p-2*p**3+9*s0*p+18*s0)/(p*(p+6))
S=X**3+s2*X**2+s1*X+s0
T4=(X-1)*S
P=X*(X**2+p*X+p*p/(p+6))
R=X*S
H=12*(p*p*(s2-p)-(p+6)*s0)
la=p**3/H; ell=K(1)/4-la; mu=p*(p+6)*s0/H
B=ell*X-mu
B1=B.evaluate(X,1)
kap=la/B1
C=(((8*p+6)*X-2*p)*B-p*X*(X-1))/(10*(2*p+3))
Pg=P+kap*S
K0=(B*B-(1+ell)*C)/la
def I(f,k=1):
    return poly.from_dict({(j+k,):v/prod(range(j+1,j+k+1))
                           for (j,),v in f.items()})
ip,iip,iiip=I(P),I(P,2),I(P,3)
delta=I(R)-I(X*R)
M=I(X**2*P)
assert ip-B*P==la*R
assert (B*Pg-ip)%T4==0 and (C*Pg-iip)%T4==0
assert K0.degree()<=2 and (K0*Pg+I(R))%T4==0
assert M==X**2*ip-2*X*iip+2*iiip
ux=B.evaluate(X,r)*((X-1)*iip-2*iiip)-(r-1)*iiip
bcore=X**2*B-(X+r)*C+(r-1)*(X-1)*kap*K0
assert (B1*(bcore*Pg-M)-ux+(1-r)*la*delta)%T4==0
# The true first cubic directly gives the marker at r and its first
# two surplus reads, not a claim that the entire cubic vanishes identically.
F=C*(B+X-1)-(X-1)*B**2
assert ((X-1)*kap*K0-C)*B1 == -F
br,cr=B.evaluate(X,r),C.evaluate(X,r)
fr=F.evaluate(X,r)
lr=br+(r*r-1)*cr/br
hr=bcore.evaluate(X,r)-lr
# Replace the fourth tap using the first identity above.
# hr = -(r+1)*F(r)/B(r) -(r-1)*F(r)/B(1).
assert hr == -(r+1)*fr/br-(r-1)*fr/B1
print("Old sample identities, quadratic K0, and compact second marker: exact")
