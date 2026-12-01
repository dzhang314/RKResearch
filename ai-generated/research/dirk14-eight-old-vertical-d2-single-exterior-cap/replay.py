"""Exact single-H, single-exterior S ingress and pinned two-pure/Simpson gates."""
from pathlib import Path
from runpy import run_path
from sympy import Rational as Q, cancel, expand, integrate, symbols

t,u=symbols("t u")
C=t*(t-1)*(t-u)
J=lambda p,v:integrate(p,(t,0,v))
su=u**3/(36*(u-1))
beta=3*(u-2)*(u-1)
assert expand(J(C,1)-(2*u-1)/12)==0
assert expand(J(C,u)-u**3*(2-u)/12)==0
assert cancel(-J(C,u)-beta*su)==0
nu=-J(C,1)/beta
assert cancel(su/nu-u**3*(2-u)/(2*u-1))==0
assert expand(beta-6*(1-u)*(1-2*u)+9*u*(u-1))==0
v=x=2*u
P=t*(t-u)*(t-v)
assert expand(P.subs(t,1)-((1-u)*(1-2*u)))==0
print("Exact exterior S inlet, same-H-clock affine offset and guarded waiting cubic pivot.")
base=Path(__file__).resolve().parent.parent
run_path(str(base/"dirk14-eight-old-one-local-axis-small-support-cap"/"replay.py"),run_name="__main__")
