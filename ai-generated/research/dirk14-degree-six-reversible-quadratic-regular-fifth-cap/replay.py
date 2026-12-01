"""Literal fourth-prefix ingress plus exact fifth determinant assertions."""
from pathlib import Path
from runpy import run_path

base=Path(__file__).resolve().parent.parent
p=run_path(str(base/"dirk14-degree-six-reversible-quadratic-four-rows"/"replay.py"))
x,g=p["nodes"],p["heights"]
v,f=p["V"],p["F"]
I,O,Q=p["I"],p["O"],p["Q"]
f0=f[0]
assert abs(f0)>Q(".05") and all(0 not in z for z in x+g)
assert 0 not in v[2]
a=v[0]/(v[2]*f0*f0)
b=v[1]/(v[2]*f0)
ff=f[1]
Dd,Ed=16*a-3*b*b,8*a-b*b
Fden=2*a*b*ff-Ed
guards=[a,b,Dd,Ed,6*a-b*b,Fden,3*ff+1,ff-1]
assert all(0 not in z for z in guards)
w=-2*a*b/Ed
assert 0 in w*f0-x[3] and 0 not in w
lc=-Ed**3*(3*ff+1)/(240*(6*a-b*b)*Dd*Fden)
assert 0 not in lc
print("All guarded normalized denominators and the true fifth determinant coefficient are live on the exact published four-row head.")
run_path(str(Path(__file__).with_name("symbolic.py")))
