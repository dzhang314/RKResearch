"""Exact arithmetic prerequisites for the middle-y effective third contact."""
from pathlib import Path
from runpy import run_path
from sympy import cancel, fraction, invert, rem, symbols

r=symbols("r")
D=r*r-4*r+1
U=r*r-3*r+1
z=-r*(r+1)/D
s2=r**3*(2-r)/(2*r-1)
s3=r**3*(r-2)*(r+1)**2*(5*r*r-14*r+5)/D**4


def pol(q):
    n,d=fraction(cancel(q))
    return rem(rem(n,U,r)*invert(d,U,r),U,r)


assert pol(z-1-r)==0
assert pol(s2+r)==0
assert pol(s3+5*(1+s2))==0
print("Exact old effective third pure-factor guards yield the balanced polar heights in both real embeddings.")
base=Path(__file__).resolve().parent.parent
for sub in ["dirk14-eight-old-one-local-axis-small-support-cap",
            "dirk14-eight-old-one-local-axis-regular-third-cap",
            "dirk14-eight-old-one-local-axis-monomial-third-cap",
            "dirk14-eight-old-one-local-axis-lobatto-repeat-cap"]:
    run_path(str(base/sub/"replay.py"),run_name="__main__")
