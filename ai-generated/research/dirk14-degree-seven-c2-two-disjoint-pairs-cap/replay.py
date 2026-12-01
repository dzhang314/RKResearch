"""Exact low-degree physical retap and narrow-flag obstruction."""
from pathlib import Path
from hashlib import sha256
from math import prod
from sympy import Poly, QQ, Rational as Q, cancel, expand, interpolate, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring

root = Path(__file__).resolve().parents[1]
prior = root / "dirk14-eight-old-diffuse-d2-separated-five-cap" / "README.md"
assert sha256(prior.read_bytes()).hexdigest() == "ad26b4c8fbba8134000fd88a7e3ad1ff82bcc955c6c3a9c1ea11e1daadcced96"

s,t,A,B,g,H,a,b,W,L,c0,c1,p0,p1,ps,pt,d,z = symbols(
    "s t A B g H a b W L c0 c1 p0 p1 ps pt d z"
)
m = (a+b)/b
later = (W-L)/m
h2 = H/b
gb = H/(a+b)
assert cancel((W-later)-a*later/b-L) == 0
assert cancel(later*h2-(W-L)*gb) == 0
cs = {c1:A*s+B*t,c0:A+B-A*s-B*t}
xi = c0*p0+c1*p1-A*ps-B*pt
assert expand(xi.subs({p0:1,p1:1,ps:1,pt:1}).subs(cs)) == 0
assert expand(xi.subs({p0:0,p1:1,ps:s,pt:t}).subs(cs)) == 0
assert cancel((W*ps+z).subs(W,L)-(L*ps+z)) == 0
assert cancel(b*h2*d-H*d) == 0
assert cancel((Q(1,2)-Q(1,4))/(Q(1,2)-Q(1,3))-Q(3,2)) == 0
print("Original physical pair tap, both effective head retaps, and undivided zero-pool self mark: exact.")

x,r,z = symbols("x r z")
def Js(p):
    return sum(a*x**(i+1)/(i+1) for (i,),a in Poly(p,x).terms())
C3 = x*(x-1)*(x-r)
assert expand(Js(C3).subs(x,r)-r**3*(2-r)/12) == 0
assert Js(C3).subs({x:Q(1,2),r:Q(1,2)}) != 0
assert expand(r*r*(2-r)-(2*r-1)+(r-1)*(r*r-r+1)) == 0
assert expand(r*(2-r)-(2*r-1)-(1-r*r)) == 0
assert expand(2-r-(2*r-1)+3*(r-1)) == 0
C = x*(x-1)*(x+1)*(x-z)
mol = interpolate([(y,cancel(-6*Js(C).subs(x,y)/y**2)) for y in (1,-1,z)],x)
assert cancel(mol-(3*z*x*x+8*x-18*z)/10) == 0
print("True cubic-hull second height and exact monomial failure of the affine fourth multiplier.")

F,r,a=field("r a",QQ)
S,x=ring("x",F)
one=F.one
def ev(p,t):
    return sum((v*t**i for (i,),v in p.items()),F.zero)
def J(p):
    return sum((v*x**(i+1)/(i+1) for (i,),v in p.items()),S.zero)
def ip(xs,ys):
    return sum((v*prod((x-z)/(t-z) for z in xs if z!=t)
                for t,v in zip(xs,ys)),S.zero)

def data(r,a):
    b=-(2*a*r*r+a*r-a-3*r*r)/(r*(2*r-1))
    c=1-a-b
    L=(a*x+b*x*x+c*x**3)/6
    I=J(L)
    f1=-6*ev(I,one)
    fr=-ev(I,r)/ev(L,r)
    g=(fr-f1)/(r-1)
    f=f1-g
    k=c*(one/4+g)/6
    z=-a*f/(6*k*r)
    C=x*(x-1)*(x-r)*(x-z)
    assert I+L*(f+g*x)==k*C
    return b,c,L,z,C

b,c,L,z,C=data(r,a)
xs=[one,r,z]
Q4=ip(xs,[-ev(J(C),t)/ev(L,t) for t in xs])
P=(2*r-1)*(r*r-4*r+1)*a+3*r*r*(r+1)
U=8*a*a*r**4-28*a*a*r**3+30*a*a*r*r-13*a*a*r+2*a*a-6*a*r**4-3*a*r**3+3*a*r*r+18*r**4
assert 5*(r-2)*(-2*a*r+a+r*r+r)*U*Q4[(2,)] == -6*r*P*P
av=-3*r*r*(r+1)/((2*r-1)*(r*r-4*r+1))
bv,cv,Lv,zv,Cv=data(r,av)
D=6*av*av+6*av*bv-6*av+bv*bv
assert D*zv==av*bv
assert zv == -r*(r+1)/(r*r-4*r+1)
print("Cleared true fourth-multiplier collinearity and exact third-clock equality Dz=ab.")

y,k,g,B1,Qu,Fy,M,Aa,Da,ab,d,KB0,KB1,R0,R1 = symbols(
    "y k g B1 Qu Fy M Aa Da ab d KB0 KB1 R0 R1"
)
assert expand(((1-g)*B1-Fy**2+k*Qu).subs({B1:0,Qu:0})) == -Fy**2
gate = k*B1-Fy*M-k*y*(ab-Da*y)/(10*Aa)
assert expand(gate.subs({B1:0,Fy:0})+k*y*(ab-Da*y)/(10*Aa)) == 0
centred = KB1-y*KB0-R1+y*R0
assert expand(centred.subs({R0:KB0+d,R1:KB1+d*y})) == 0
assert [j-3 for j in (3,4,5)] == [0,1,2]
assert [j+1 for j in range(2)] == [1,2]
print("Exact zero-pool centered mark and undivided fourth-contact identity at the functional label.")
