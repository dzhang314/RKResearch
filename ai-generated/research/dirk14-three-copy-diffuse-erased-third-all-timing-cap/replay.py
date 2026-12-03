#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys
import sympy as S

base = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parents[1]
dir0=base/"dirk14-three-copy-diffuse-erased-third-sixth-cap"
manifest=(dir0/"SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest()=="8318d9ec63825ddad743b1cfce4bc51d474e67d277348b7378dbf29702c8c855"
for line in manifest.decode().splitlines():
    h, fn = line.split(maxsplit=1)
    assert sha256((dir0/fn).read_bytes()).hexdigest()==h
src=(dir0/"replay.py").read_text()
start="from sympy.polys.fields import field\n"
stop='\nprint("Sixth contact:'
assert src.count(start)==src.count(stop)==1
code=start+src.split(start)[1].split(stop)[0]
ns={"S":S}
exec(compile(code,str(dir0/"replay.py"),"exec"),ns)
r,u,z,v,t=(ns[n] for n in ("r","u","z","v","t"))
one,zero=(ns[n] for n in ("one","zero"))
F, J1,T1, J2=(ns[n] for n in ("F","J1","T1","J2"))
J,h,fit,mu,Sc,val=(ns[n] for n in ("J","h","fit","mu","Sc","val"))
D3,D4,D5,m0,m1,m2=(ns[n] for n in ("D3","D4","D5","m0","m1","m2"))
A4,K4=ns["A4"],ns["K4"]
c=S.cancel
rs,us,zs=S.symbols("r u z")
Ur=rs*rs-3*rs+1
K7=7*rs*rs-22*rs+7
def expr(p):return p.as_expr()
def subst(p,x):return c(expr(p).subs(zs,x))
def nom(p):return S.fraction(c(p))[0]
def red(f):
    a,b=S.fraction(c(f))
    D=S.QQ.frac_field(us,zs)
    m=S.Poly(Ur,rs,domain=D)
    a=S.Poly(a,rs,domain=D).rem(m)
    b=S.Poly(b,rs,domain=D).rem(m)
    return c((a*S.invert(b,m)).rem(m).as_expr())

# Repeating an earlier live clock with the third erased physical stage.
g=S.Symbol("g")
assert S.expand(S.Rational(9,5)-(1+S.Rational(1,2)+S.Rational(1,4)))==S.Rational(1,20)
assert S.expand(S.Rational(4,3)-g+16*(S.Rational(1,3)+g/2)-S.Rational(32,5)-7*g)==S.Rational(4,15)

# The only pure scalar-compatible immediate reawakening of u is the Gaussian one;
# check its first true marked self in both embeddings, not a pooled action.
p02=fit([zero,one,r],[zero,(1-u)/6,(r-u)*t])
F3=h([zero,one,r])
aU=val(J(F3),u)/val(F3,u)
debtU=val(J(p02),u)-aU*val(p02,u)
assert red(expr(debtU).subs(us,rs+1)-5*(2*rs-5)*(29*rs-11)/72)==0
assert S.gcd((2*rs-5)*(29*rs-11),Ur)==1
print("No erased third proper repeat, nor an immediate return at row five: the original Gaussian self read is nonzero.")

# The sixth row may be a repeat, so the separated determinant alone is not sufficient.
A=expr(A4)
Jx=[subst(J1,x)for x in (1,rs,expr(v))]
Kx=[c(subst(J2,x)/(us-1))for x in (1,rs,expr(v))]
assert S.gcd(nom(Jx[0]),nom(Kx[0]))==1
assert c(S.gcd(nom(Jx[1]),nom(Kx[1]))/rs**5) in (1,-1)
assert c(Jx[2]-rs**5*(rs+1)**4*Ur*K7/(60*A**6))==0
assert c(Kx[2]-rs**5*(rs+1)**4*Ur*K7/(40*(2*rs-1)*A**6))==0
Sfv=val(Sc(F,[D3,D4,D5]),v)
assert Sfv==(u-v)*(-3*r*(r+1)*(r*r-3*r+1)/A4)/(10*(r-2)*(u-1))
P0=nom(subst(J1,us)/us**3)
P1=nom(subst(J2,us)/(us**3*(us-1)))
assert c(S.resultant(P0,P1,us)-200*rs**4*(rs+1)*A**2*Ur**2*K7)==0
for p,e in ((Ur,2),(K7,1)):
    assert S.Poly(p,rs).is_irreducible
    root=S.Poly(p,rs).real_roots()[0]
    RK=S.QQ.algebraic_field(root)
    v0=RK.to_sympy(RK.convert(expr(v).subs(rs,root)))
    ap,bp=[S.Poly(a.subs(rs,root),us,domain=RK)for a in (P0,P1)]
    assert ap.gcd(bp)==S.Poly((us-v0)**e,us,domain=RK)
print("The only sixth-row repeated-label survivor is the literal polar return at v, r^2-3r+1=0.")

# For that actual survivor, evaluate the seventh raw scalar tests in the same
# quadratic quotient. Earlier physical contributions of the true pair persist.
modJ=-z**3*(z-v)**3/30
modT=(z-u)*(4*r-2)*(z-v)*(z-v/2)/(5*(u-1))
SF=val(Sc(F,[D3,D4,D5]),z)
modSF=3*(z-u)*((2*r-1)*z-7*r+3)/(5*(u-1))
assert red(expr(J1-modJ))==red(expr(T1-modT))==red(expr(SF-modSF))==0
assert S.gcd(3-7*rs,Ur)==1
g_z=-J1/T1
self_z=(val(J(F),z)+g_z*SF)/val(F,z)
p=ns["p"]
f=mu([-v,one],p)
tar=val(m2,z)-(u+v)*val(m1,z)+u*v*val(m0,z)
debt=val(J(f),z)+g_z*val(Sc(f,[D3,D4,D5]),z)+self_z*((z-u)*(z-v)*g_z-val(f,z))-g_z*tar
want=5*(2*r-5)*z**3*(u-1)*(z-1)*(z-r)*(z-v)**3/(12*(2*z-v)**2)
assert red(expr(debt-want))==0
assert S.gcd((4*rs-2)*(2*rs-5),Ur)==1
print("Seventh row: every live regular, live polar, or erased new receiver is excluded by its original reads.")
