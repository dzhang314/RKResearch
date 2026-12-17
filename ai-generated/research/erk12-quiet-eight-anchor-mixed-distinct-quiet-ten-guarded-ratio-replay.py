"""Quiet raw10, distinct mixed 11/12: guarded ratio and finite scalar projection."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from sys import argv
from sympy import *

assert len(argv)==2
provider=Path(argv[1])
assert sha256(provider.read_bytes()).hexdigest()=="3dd9e3693a478ef3918c1f6b80331f20b55728bd223e147ad976c86583cd40ce"
old=run_path(str(provider))
Y,a,m,D5,A=(old[name] for name in ("Y","a","m","D","U"))
C,G,R,E=symbols("C G R E")
def J(z):return z*z-(3*z-m)/(2*(2-m))
def P(z):return (z-G)*J(z)
def ell(z):return z*(z-1)**2/4
def M(z):return z*z*(6*z*z-15*z+10)/120
def q(z):return (z-G)*(z-m)
def n(z):return -6*z*z+9*z-1+cancel((P(1)-P(z))/((1-z)*P(1)))

Qe=C*C-5*C+5
e0=C*(5-4*C)/(2*Qe)
dG=R*(C-m)-m*(C-1)
g0=R*C*(1-m)/dG
lam=-q(C)*ell(C)/((C-1)*M(C))
bc=q(C)*(C-1)*(C-S.Half)/ell(C)
br=4*(m-1)*(R-G)
B0=2*E-G-m+(bc*(R-E)+br*(E-C))/(R-C)
Sh=factor((n(R)*q(C)+30*(C-1)*M(C)*q(R)/ell(C)).subs(G,g0))
Th=factor((B0+lam*(E-1)).subs({G:g0,E:e0},simultaneous=True))
# Retain only the core after the explicitly guarded factors.
U=cancel(Sh*m*(C-1)*(R-1)*(m-1)*dG/(C*R*(m-C)*(m-R)))
V=cancel(Th*(C-R)*Qe*dG)
assert Poly(U,C,R,m).degree_list()==(2,2,2)
assert Poly(V,C,R,m).degree_list()==(4,2,2)
F=6*C**4-27*C**3+45*C*C-30*C+5
N=9*C**3-36*C*C+51*C-25
assert gcd(F,N)==1
res=C*R*(C-1)*(C-R)**2*(R-1)*(2*R-1)*(4*R-3)*(F*R-C*N)**2
assert expand(resultant(U,V,m)-res)==0

def slice_check(c,p,mm,expected):
    ac=Poly(A.as_expr().subs(m,mm),a,modulus=p)
    dc=Poly(D5.subs(Y,a*c)-c**3*(2*c*c-6*c+5)*D5.subs(Y,a),a,modulus=p)
    assert (ac.degree(),dc.degree())==(12,5)
    leads=(int(ac.LC())%p,int(dc.LC())%p)
    assert leads==expected and ac.gcd(dc).degree()==0
    return p,c,mm,*leads

exc=[]
for R0,z1,z2,tail,Q4,p,c,mm,leads in (
    (S.Half,-4/(m-1),4/(m-1),-2*C*(2*C-1),
     12*C**4-45*C**3+57*C*C-20*C-5,17,10,12,(4,4)),
    (Rational(3,4),-16/m,16/m,2*(C-1)*(4*C-3),
     18*C**4-63*C**3+69*C*C-10*C-15,13,4,4,(7,7)),
):
    v1=Poly(cancel(z1*U.subs(R,R0)),m)
    v2=Poly(cancel(z2*V.subs(R,R0)),m)
    assert v1.degree()==v2.degree()==1
    assert expand(resultant(v1.as_expr(),v2.as_expr(),m)-tail*Q4)==0
    w=Poly(Q4,C)
    assert w.is_irreducible and w.LC()%p and w.eval(c)%p==0
    lead=int(v1.nth(1).subs(C,c))%p
    assert lead and -int(v1.nth(0).subs(C,c))*pow(lead,-1,p)%p==mm
    exc.append(slice_check(c,p,mm,leads))

r0=C*N/F
assert factor(r0-C)==-3*C*(C-2)*(C-1)*(2*C*C-6*C+5)/F
P0=cancel(U.subs(R,r0)*F**2/(C-1))
p0=Poly(P0,C,m,domain=ZZ)
assert p0.degree_list()==(9,2) and len(p0.terms())==27 and p0.content()==1
assert gcd_list(Poly(P0,m).all_coeffs())==1
assert cancel(V.subs(R,r0)*F**2-C*(2*C*C-6*C+5)*P0)==0
T=3*C**3-6*C*C+5
disc=Poly(discriminant(P0,m),C)
co=disc.exquo(Poly(C*C*(C-1)**2*T,C))
assert Poly(T,C).is_irreducible and co.degree()==11 and co.gcd(Poly(T,C)).degree()==0
assert expand(P0.subs(C,Rational(5,4))-25*(517*m*m+30*m-775)/131072)==0
assert Poly(P0,C,m,modulus=73).eval(C,56).eval(16)%73==0
finite=slice_check(56,73,16,(20,15))
print("quiet eight quiet raw10 ratio",[(p,c,v) for p,c,v,_,_ in exc],
      "finite",finite,"degrees",p0.degree_list(),len(p0.terms()))
