"""Exact same-label Simpson calibration and pure P4 determinant."""
from pathlib import Path
from runpy import run_path
from sympy import Rational as Q, expand, integrate, symbols

t,u,H,x=symbols("t u H x")
y=2*u
C=t*(t-u)*(t-y)
card=t*(t-y)/(u*(u-y))
J=lambda p,v:integrate(p,(t,0,v))
Y0=(u-y)*H*J(card,y)
assert J(C,y)==0 and J(t*C,y)==-4*u**5/15
assert Y0==-4*u*u*H/3
lam=-u**3/(5*H)
assert expand(J(t*C,y)+lam*Y0)==0
assert expand(lam*(u-y)*H)==u**4/5
print("Unequal same-clock rows force Y outside W10 and calibrate the exact Simpson degree-four defect.")
base=Path(__file__).resolve().parent.parent
run_path(str(base/"dirk14-eight-old-one-local-axis-simpson-cap"/"replay.py"),run_name="__main__")
run_path(str(base/"dirk14-eight-old-vertical-d2-three-proper-cap"/"replay.py"),run_name="__main__")
