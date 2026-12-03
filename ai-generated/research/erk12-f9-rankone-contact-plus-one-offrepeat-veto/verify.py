"""Signed three-pure-read checks for every early placement of the repeat mate."""
from hashlib import sha256
from pathlib import Path
import os
import sympy as S

P=Path(__file__).resolve().parent
base=P.parent/"erk12-f9-rankone-contact-pair-terminal-veto"
if not base.exists():
    base=Path(os.environ["RK_RESEARCH_DIR"])/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()==(P/"source-laws.sha256").read_text().strip()
x,y,t=S.symbols("x y t")
q=S.symbols("q")
def need(f):
    assert S.cancel(f)==0

# Adjacent mates, first active; A and B are the total old/ordinary repeat taps.
A,B=S.symbols("A B")
d=S.solve([A+B-x,t*A+x*B-x*x/2],[A,B])
b=S.factor(d[B])
need(b-x*(x-2*t)/(2*(x-t)))
u=S.factor(t*d[A]/b)
need(u-x*t/(x-2*t))
gy=y*(-t*x+(t+x)*y/2-y*y/3)
gx=t*t*d[A]+x*x*d[B]-x**3/3
hy=t*y*(x-y/2)/((x-t)*u)
hx=b
need(S.factor(gy*hx-gx*hy) + x*y*(x-2*t)*(x-y)**2/(6*(x-t)))
print("adjacent/live first: exact square obstruction and live x=2t exception excluded by MD")

# Exactly one singleton between the two mates (first active).
u=t*(2*x-y)/(y-2*t)
by=y*(y/2-t)/(x-t)
need(-t*y*(x-y/2)/(x-t)+u*by)
A,B,C=S.symbols("A B C")
d=S.solve([A+B+C-x,t*A+x*B+y*C-x*x/2,-t*A+u*B],[A,B,C])
b=S.factor(d[B]); c=S.factor(d[C])
need(b-x*(2*y-x)*(y-2*t)/(2*y*(x-t)))
need(c-x*(x-y)/y)
gx=t*t*d[A]+x*x*b+y*y*c-x**3/3
need(S.factor(gy*b-gx*by)-x*y*(y-2*t)*(x-y)**2/(6*(x-t)))
print("one intervening/live first: actual signed cross and live y=2t, 2y=x guards")

# Silent reverse first copy. The anti tap is H=A*t/D_p, hence compare G/A.
need((t*t*2*t-(2*t)**3/3)/(2*t)+t*t/3)
a_y=y*(2*t-y/2)/t
G_y=gy.subs(x,2*t)
need(S.factor(G_y+a_y*t*t/3)+y*(y-2*t)**2/3)
A,C=S.symbols("A C")
d=S.solve([A+C-x,t*A+2*t*C-x*x/2],[A,C])
G_x=t*t*d[A]+(2*t)**2*d[C]-x**3/3
need(S.factor(G_x+d[A]*t*t/3)+x*(x-2*t)**2/3)
print("silent first repeat copy: both adjacent and single-intervener original read squares")

# After two singleton recipients before the return of the mate, only one
# true previous ordinary singleton is available at the second recipient.
Y,r=S.symbols("Y r")
a=(Y*r-1)-(Y**2*r-1)/2
b=(Y*r-1)-(Y**3*r-1)/3
need(S.factor(S.resultant(a,b,r))+Y*(Y-1)**2/6)
print("at least two intervening: exact one-donor resultant -Y*(Y-1)^2/6")
