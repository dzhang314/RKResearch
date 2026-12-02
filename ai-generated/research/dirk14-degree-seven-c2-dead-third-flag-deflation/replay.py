"""Exact zero-event deflation and independent outward fifth-row veto."""
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from sympy import Poly, cancel, expand, symbols
import sys

x,z,y,h,kx,kz,Px,Pz,Fy,Fz,T,d,j=symbols("x z y h kx kz Px Pz Fy Fz T d j")
lam=(x-1)/(1-z)
hp=h*(x-z)/(1-z)
assert cancel(1+lam-(x-z)/(1-z))==0
Kp=(1-z)*(kx-kz)/(x-z)+kz
assert cancel(h*(kx+lam*kz)-hp*Kp)==0
assert cancel(h*(Px+lam*Pz)/(1-z)-hp*((Px-Pz)/(x-z)+Pz/(1-z)))==0
assert lam.subs(x,1)==0
co=symbols("a0:5")
for deg in range(1,5):
    F0=sum(co[i]*x**i for i in range(deg+1))
    Q=Poly(cancel((F0-F0.subs(x,z))/(x-z)),x)
    assert Q.degree()==deg-1
print("Exact causal scalar and two-mark deflations; divided differences lower degrees without a dead-weight division.")

ny=lam.subs(x,y)
ry=(1-z)*Fy+(y-z)*d*y**j
rz=(1-z)*Fz
assert cancel((ry+ny*rz)/(y-z)-(1-z)*(Fy+ny*Fz)/(y-z)-d*y**j)==0
assert all(expand(T*z**(i+1)-z*T*z**i)==0 for i in range(2))
print("Exact cancellation of an earlier hidden tap and transport of an unchanged second exceptional self.")

p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-c2-dead-third-off-prefix"
assert sha256((p/"SHA256SUMS").read_bytes()).hexdigest()=="92c05467f3bd0d090d8e2f09fc9d9f3e5299fc4d61886b3379eff86a0937277d"
sys.path.insert(0,str(p))
sp=spec_from_file_location("positive_prefix",p/"replay.py")
mod=module_from_spec(sp); sp.loader.exec_module(mod); sys.path.pop(0)
D=mod.fixture()
x,r=D["x"],D["r"]
den=r*r-4*r+1
assert mod.live(den)
z=-x*r*(r+1)/den
assert mod.A(F(79,100))<z<mod.A(F(82,100))
assert all(mod.live(z-u) for u in D["roots"])
print("Frozen positive prefix independently replayed; every unused physical scalar root fails the forced next clock.")
