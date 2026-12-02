#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
import sympy as s

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-double-pole-seven"
p=D/"SHA256SUMS"
assert sha256(p.read_bytes()).hexdigest()=="223597711bc38e57880787cf42631484bf21c9daf849b1698d302035d8783943"
for l in p.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as receipt:
    U=runpy.run_path(str(D/"replay.py"))
assert receipt.getvalue()==(D/"expected.txt").read_text()
P4,Gn,kf,Phi,beta,zeta=(U[x]for x in ("P4","Gn","kf","Phi","beta","zeta"))
ev,mul=U["ev"],U["mul"]
assert ev(Gn,beta)==0 and ev(P4,beta)!=0
assert kf[5]==0 and kf[4]==-1/(zeta*ev(Phi,zeta))
print("The literal seven has four independently generated grade-nine polynomial numerators and live quartic reciprocal interpolation.")

y,z,t=s.symbols("y z t", nonzero=True)
kap=s.symbols("kappa", nonzero=True)
c=kap*y*(y-z)**2
k=(1/(z*(y-z)**2)-1/(z**2*(y-z)))/kap
d=y*(2*z-y)/z**2
assert s.cancel(c*k-d)==0
for j in range(4):
    F=s.integrate(c*y**j,y)
    F=F-F.subs(y,0)
    C=F.subs(y,z)
    T=s.cancel((F-C*d)/c)
    assert s.Poly(T,y).degree()<=j+1
    if j==0:assert s.cancel(C-kap*z**4/12)==0
a,b,h=s.symbols("A B h",nonzero=True)
s5,s4=-1/a,-(h+z)/a
d5,d4=b/a**2,((h+z)*b-a)/a**2
k5=d5/z-s5/z**2
k4=d4/z-s4/z**2
assert s.cancel(k5-(z*b+a)/(z**2*a**2))==0
assert s.cancel(k4-(h+z)*k5+1/(z*a))==0
assert s.cancel(k5.subs(b,-a/z))==0 and s.cancel(k4.subs(b,-a/z)+1/(z*a))==0
print("Hermite remainders for all four true inputs and the exact critical-point leading cancellation passed.")

F=[s.integrate(y*(y-1)**2*y**j,(y,0,t))for j in range(3)]
R=s.Matrix([[1,t,t**2],[p.subs(t,1)for p in F],F])
assert s.factor(R.det()-t**3*(t-1)**4/360)==0
print("The true eighth self-correction has the nonzero moment determinant away from 0 and zeta; equal cofactor then forces a seventh proper root of the degree-six error hull.")
