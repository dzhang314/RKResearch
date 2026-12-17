"""Quiet eight, distinct mixed 11/12, quiet raw10 at reflected zero."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from sys import argv
from sympy import *

assert len(argv)==2
source=Path(argv[1])
assert sha256(source.read_bytes()).hexdigest()=="3dd9e3693a478ef3918c1f6b80331f20b55728bd223e147ad976c86583cd40ce"
old=run_path(str(source))
Y,a,m,D5,A=(old[k] for k in ("Y","a","m","D","U"))
C,G,R,E=symbols("C G R E")

def J(z):return z*z-(3*z-m)/(2*(2-m))
def P(z):return (z-G)*J(z)
def ell(z):return z*(z-1)**2/4
def M(z):return z*z*(6*z*z-15*z+10)/120
def q(z):return (z-G)*(z-m)
def n(z):return -6*z*z+9*z-1+cancel((P(1)-P(z))/((1-z)*P(1)))

# The genuine KA predecessor compared with the two K-marked reads.
I_M=sum(co*Y**(j+1)/(j+2) for (j,),co in Poly(M(Y),Y).terms())
rhs=cancel(I_M.subs(Y,C)/M(C))
assert rhs==cancel(C*(2*C*C-6*C+5)/(2*(6*C*C-15*C+10)))
assert cancel((rhs-S.Half*(C-E)/(1-E)).subs(
    E,C*(5-4*C)/(2*(C*C-5*C+5))))==0
C0=Rational(5,4)
assert C0**3*(2*C0*C0-6*C0+5)==Rational(625,512)

# Only the true H11/H12 comparison and the single column10 H coefficient.
d=C*G+C*m-C-G*m
R0=G*m*(C-1)/d
lam=-q(C)*ell(C)/((C-1)*M(C))
bc=q(C)*(C-1)*(C-S.Half)/ell(C)
br=4*(m-1)*(R-G)
B=2*E-G-m+(bc*(R-E)+br*(E-C))/(R-C)
first=n(R)*q(C)+30*(C-1)*M(C)*q(R)/ell(C)
second=B+lam*(E-1)
first=cancel(first.subs(R,R0).subs(C,C0))
second=cancel(second.subs(R,R0).subs({C:C0,E:0}))
N1=(16*G**2*m**2-27*G**2*m+10*G**2-37*G*m**2+73*G*m-35*G
    +20*m**2-45*m+25)
N2=(944*G**2*m**2-2100*G**2*m+1125*G**2-2600*G*m**2+5650*G*m-3000*G
    +1625*m**2-3500*m+1875)
assert cancel(first-G*m*(4*G-5)*(4*m-5)*N1/(16*(G-1)*(m-1)*(4*G*m-5*G-5*m+5)**2))==0
assert cancel(second-N2/(5*(24*G*m-25*G-25*m+25)))==0
prim=517*m*m+30*m-775
assert expand(resultant(N1,N2,G)+100*m*m*(m-1)**2*(4*m-5)*(17*m-20)*prim)==0

pp=73
Z=Poly(512*D5.subs(Y,C0*a)-625*D5.subs(Y,a),a,modulus=pp)
assert Z.degree()==5 and int(Z.LC())%pp==15
Q=Poly(prim,m,modulus=pp)
assert Q==Poly(6*(m-16)*(m-52),m,modulus=pp)
ms=[20*pow(17,-1,pp)%pp,16,52]
assert ms==[57,16,52]
leads=[]
gcds=[]
for mm in ms:
    Ap=Poly(A.as_expr().subs(m,mm),a,modulus=pp)
    assert Ap.degree()==12 and not Ap.LC()%pp==0
    leads.append(int(Ap.LC())%pp)
    gcds.append(Ap.gcd(Z).degree())
assert leads==[20,20,63] and gcds==[0,0,0]
print("quiet eight distinct mixed10 quiet unit",pp,ms,leads,gcds)
