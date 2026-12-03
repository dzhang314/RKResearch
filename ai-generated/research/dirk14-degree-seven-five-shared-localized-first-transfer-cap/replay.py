#!/usr/bin/env python3
"""Same scalar fourth condition for a localized proper marker."""
from hashlib import sha256
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent.parent
pins={
    "dirk14-degree-seven-five-shared-usable-donor-lemma":
        "ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728",
    "dirk14-degree-seven-five-shared-erased-third-quartic-cap":
        "e84e1b551b73f670c2b64c6076f70916172352506dfe174376ac6b8fc34ce8f6",
}
for name,sha in pins.items():
    assert sha256((here/name/"SHA256SUMS").read_bytes()).hexdigest()==sha
x,s,t,z,h=S.symbols("x s t z h")
Q=S.Rational
I=lambda f,y:S.integrate(f,(x,0,y))
g2=I(x*(x-s),s)  # Donor polynomial vanishing at origin and the receiver.
assert g2==-s**3/6
g2=S.cancel(g2/(1-s)/6)
delta=S.cancel(-I(x*(x-1)*(x-s),s)/g2)
assert S.cancel(delta-3*(s-2)*(s-1))==0
T=S.expand(6*(1-s)*(1-t)-delta)
assert S.expand(T-3*(1-s)*(s-2*t))==0
g3=S.cancel(I(x*(x-s)*(x-t),t)/T)
assert S.cancel(g3/g2-t**3*(2*s-t)/(s**3*(2*t-s)))==0
ht=S.cancel((s**3/6)*g3*(z-s)/(g2*(z-t)))
assert S.cancel(ht-t**3*(2*s-t)*(z-s)/(6*(2*t-s)*(z-t)))==0
assert S.expand(s*t+(s+t)*z-(s+t+z)*(s+t)+s*s+s*t+t*t)==0
print("The actual localized cubic ratios and the auxiliary erased quartic contact agree exactly.")
