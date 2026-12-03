#!/usr/bin/env python3
"""Repeated printed return: exact necessary transfer to the erased-third quartic."""
from hashlib import sha256
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent.parent
d=here/"dirk14-degree-seven-five-shared-erased-third-quartic-cap"
assert sha256((d/"SHA256SUMS").read_bytes()).hexdigest()==(
    "e84e1b551b73f670c2b64c6076f70916172352506dfe174376ac6b8fc34ce8f6")
assert sha256((d/"replay.py").read_bytes()).hexdigest()==(
    "802518de01ad6c156ee8364789f90d545055235a272812db77fd79f79c1c5955")
x,r,h,p,t,q=S.symbols("x r h p t q")
Q=S.Rational
delta=3*(1-r)*(2-r)
beta=Q(3,2)-delta/2
g=Q(1,12)
gh=h/2+(r-Q(1,2))*(h-Q(1,6))/delta
assert S.cancel((1+r)*h-(2*r-1)/12-beta*h-delta*gh)==0
u1,u2=h/(h-Q(1,6)),-Q(1,6)/(h-Q(1,6))
assert S.cancel(u1+u2-1)==0 and S.cancel(u1/6+u2*h)==0
eff=S.cancel(u1*g+u2*gh)
assert S.cancel(eff+(r-Q(1,2))/(6*delta))==0
gr=r**3/(36*(r-1))
assert S.cancel(gr/eff-r**3*(2-r)/(2*r-1))==0
h_t=(p**3/6)*(gr/eff).subs(r,t/p)*(p-q)/(t-q)
assert S.cancel(h_t-t**3*(2*p-t)*(q-p)/(6*(2*t-p)*(q-t)))==0
w,y,k,d0,fr,b=S.symbols("w y k d0 fr b")
Ln=w*(x-q)*k*d0*fr
assert S.cancel((-w*fr-b/((q-x)*k*d0))*d0-(b-Ln)/((x-q)*k))==0
assert S.expand(p*t+(p+t)*q-(p+t+q)*(p+t)+p*p+p*t+t*t)==0
print("The literal unequal repeat cubic and weighted shared pool transfer to the same erased-third quartic.")
