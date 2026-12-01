"""Transfer original truthful-average alias and high tests to the first real interleave."""
import os, runpy
from pathlib import Path
from hashlib import sha256
import sympy as S
prior=Path(os.environ.get("RK_TRUTHFUL_AVERAGE_PACKET",
            str(Path(__file__).resolve().parent.parent/"erk12-f8-four-shared-truthful-average-veto")))
assert sha256((prior/"MANIFEST.sha256").read_bytes()).hexdigest()=="8ca6f37db90164e25af0df51d80a277d8e4511b86d6f01f5103b783ec972eb53"
assert sha256((prior/"verify.py").read_bytes()).hexdigest()=="643f6747c64b2da9271cbd2d08a15e84855d6c35a45ed87bf49f60f79d7f422e"
eq=lambda e,f=0:S.cancel(e-f)==0
Y,t,r,s,z,B,m,A0=S.symbols("Y t r s z B m A0")
q=Y*(Y-1)*(Y-t)/(r*(r-1)*(r-t))
assert eq(q.subs(Y,1)) and eq(q.subs(Y,t)) and eq(q.subs(Y,r),1)
assert eq(S.expand(q).coeff(Y,3),1/(r*(r-1)*(r-t)))
a,b,c=S.symbols("a b c")
bm=(1-s)/(t-s);cm=(t-1)/(z*(t-s))
assert eq(bm+cm*z,1) and eq((1-t)*bm+(1-s)*cm*z)
ls=-s*s*(2*s-3)+6*t*(t-1)*B
lt=-t*t*(2*t-3)
am=-bm*lt-cm*ls
assert eq(am+bm*lt+cm*ls)
m=-t*t*(t-1)**2/4
assert eq(s**4/4+z*m-(s*s/2+S.Rational(3,2)*(s**3/3-s*s/2)),
          (s**2*(s-1)**2-z*t**2*(t-1)**2)/4)
assert eq(A0*(s**3/3-s*s/2)-A0*B*t*(t-1),-A0*ls/6)
print("actual r cardinal adds the leading coefficient test; original s←t aliases and normalized p,t,s covector match exactly")
runpy.run_path(str(prior/"verify.py"))
