"""Exact actual old-row shear and polynomial gate identities with independent a and s."""
from fractions import Fraction
from math import prod
import sympy as S
from flint import fmpq,fmpq_poly
from pathlib import Path
from hashlib import sha256
import os,sys
base=Path(os.environ.get("RK_R_HIGH_ROOT",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-r-high-root")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="2fcc03f891b5688b0fa16039a9cb7794a37758658c18e6d6d6b50a401415406f"
for row in (base/"MANIFEST.sha256").read_text().splitlines():
    h,n=row.split()
    assert sha256((base/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from general import struct,mesh
from lift3 import mesh as old_mesh

a,s,u,t,g,h=S.symbols("a s u t g h")
o,z=S.S.One,S.S.Zero
q=a*(3-2*s)/(2*(2*s-3*a))
k=(q+o/2)/a
p1=[1-k,k]
Xs=[z,a,o]
D0=lambda y:y*(y-1)
J0=lambda y:(1+s)*y**3/3-s*y*y/2-y**4/4
A=(s*s/2-s**3/3)/(a*(1-a))
B=(s**3/3-a*s*s/2)/(1-a)
rowS=[s-A-B,A,B]
dc=[z,-a*a/2,q]
def dot(v,w):return sum(x*y for x,y in zip(v,w))
for i,target in enumerate([s,s*s/2,s**3/3]):
    assert S.cancel(dot(rowS,[x**i for x in Xs])-target)==0
assert S.cancel(dot(rowS,dc))==0
ee=(1-s)/(s*s)
aA=(o/6+ee*D0(s))/(a*(1-a))
aB=a*a*aA/(2*q)
prow=[1-aA-aB-ee,aA,aB,ee]
pts=Xs+[s]
ds=dc+[z]
assert all(S.cancel(dot(prow,[x**i for x in pts])-v)==0 for i,v in enumerate([1,o/2,o/3]))
assert S.cancel(dot(prow,ds))==0
p2=[2*x-y for x,y in zip(prow,p1+[z,z])]
assert S.cancel(dot(p1,Xs)-o/2-q)==0
assert S.cancel(dot(p2,pts)-o/2+q)==0
MS=S.Matrix([[x**i for x in pts]for i in range(3)]+[ds])
assert S.cancel(MS.det()-a*a*s*s*(a-1)/(2*(2*s-3*a)))==0
sh=2*(s-a)/a
def base(row,C,D,y):
    d=dot(row,[c*d for c,d in zip(C,D)])
    P=dot(row,[x**3 for x in C])-y**4/4
    return S.cancel(d/(4*a)),S.cancel(P-sh*d)
assert tuple(map(S.cancel,base(prow,pts,ds,o)))==(S.cancel((o/6+ee*D0(s))/8),S.cancel(J0(o)))
assert tuple(map(S.cancel,base(rowS,Xs,dc,s)))==(S.cancel((s*s/2-s**3/3)/8),S.cancel(J0(s)))
Xi=[z,a,o,o];D=[z,-a*a/2,q,-q]
M=S.Matrix([[x**i for x in Xi]for i in range(3)]+[D])
assert S.cancel(M.det()-2*a*(a-1)*q)==0
row=M.inv()*S.Matrix([t-g-h,t*t/2-g*s-h*u,t**3/3-g*s*s-h*u*u,0])
pc=dot(row,[x**3 for x in Xi])+g*s**3+h*u**3-t**4/4
pd=dot(row,[x*d for x,d in zip(Xi,D)])
assert S.cancel(pd/(4*a)-(t*t/2-t**3/3+g*D0(s)+h*D0(u))/8)==0
assert S.cancel(pc-sh*pd-J0(t)-h*D0(u)*(u-s))==0
print("both actual moving a,s old pivots and all raw clean/rough action shears exact")

def Q(x=0,y=1):
    a=Fraction(x)/Fraction(y)
    return fmpq(a.numerator,a.denominator)
x=fmpq_poly([0,1])
for P,S0,U in [(Q(-2,9),Q(7,15),Q(15,11)),(Q(1,5),Q(9,17),Q(-4,5)),(Q(-3,20),Q(1,2),Q(7,5))]:
    Sx=struct(P,S0,U,Q)
    Jp=list(map(fmpq_poly,Sx["jq"]))
    Rx=list(map(fmpq_poly,Sx["S"]))
    C0=Sx["E"]
    M=Jp[0]*(Rx[1]*C0[2]-Rx[2]*C0[1])+Jp[1]*(Rx[2]*C0[0]-Rx[0]*C0[2])+Jp[2]*(Rx[0]*C0[1]-Rx[1]*C0[0])
    D=x*x*(x-1)*(x-S0)*(x-U)
    T,R=divmod(M,D)
    assert R.is_zero() and T.degree()==2
    assert T==fmpq_poly(Sx["quadratic"])
print("exact genuinely moved-s t quotient divides by all five collision orders, degree 2")

P,U,T,R=[Q(v)for v in ["-.22","1.4","1.13",".04"]]
a,b=mesh(P,Q(1,4),Q(1,2),U,T,R,Q,full=True)
c,d=old_mesh(P,U,T,R,Q,(1,2),True)
assert a==[d["eqT"],*c] and b["q3"]==d["q3"] and b["v_t"]==d["v_t"] and b["eta"]==d["eta"]
print("exact fixed-s specialization matches previous highest quadratics, cubic and both integrated r reads")
