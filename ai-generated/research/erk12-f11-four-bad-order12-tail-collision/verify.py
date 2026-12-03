"""Full rational factorization from the actual paid suffix equations."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sympy as S
from sympy.polys.fields import field
from tail import Tail,val

here=Path(__file__).resolve().parent
n="erk12-f11-four-bad-aligned-order10"
p=here.parent/n
if not p.exists():p=Path(environ["RK_RESEARCH_DIR"])/n
m=(p/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,f=line.split()
    assert sha256((p/f).read_bytes()).hexdigest()==h

K,a,u,b=field("a,u,b",S.QQ)
h=Tail(K.zero)
h.push(K.one,-K.one/2)
h.push(a,u)
p0,q0=h.gates()[0]
expected=[0,0,(a*a+2*u)/(4*a*(a-1)),-(a+2*u)/(6*a*(a-1))]
assert p0==list(map(K,expected))
qroot=-p0[2]/p0[3]
Qr=(a*a+2*u)*(-a*a+4*a*u-6*u)*(3*a*a-2*a+2*u)/(24*a*u*(a-1)**2*(a+2*u))
assert val(q0,qroot)==Qr
assert qroot-a==(a*a-4*a*u+6*u)/(2*(a+2*u))
assert qroot-1==(3*a*a-2*a+2*u)/(2*(a+2*u))
omega=h.ratio(b)
assert omega==-val(p0,b)/val(q0,b)
assert omega
h.push(b,omega)
f,=list(h.crosses())
F=-3*a*a+2*a*b+4*b*u-6*u
D=12*a*u*(a-1)**2*val(q0,b)
C=(a+2*u)*(a*a+2*u)**3/(8*a*(a-1)*F*D)
assert f==[-b*C,C]
print("full rational cross = C*T^2*(T-1)*(T-a)*(T-b)^2")
print("C numerator is (a+2u)*(a^2+2u)^3; guarded denominator is 8*a*(a-1)*F*D")
print("first paid affine denominator at its only nonzero numerator root factors by (root-a)*(root-1)")

# Dense clean algebra of the extra tail factor, separately from the literal
# two row reductions. Use the two coefficients of the receiving interpolant.
A,B,T,aa=S.symbols("A B T a")
c=-A*A*B/(6*(A+B)*(A+aa*B))
D0=-c*aa/A+(S.Rational(1,3)-c/B)*T
N=A/2+B*T/3
W=A*T/3+B*T*T/4
Q=aa/2-(aa+1)*T/3+T*T/4
k=S.Rational(1,9)-c/(12*B)
z=-3*A/(2*B)
assert S.cancel(N*D0+c*Q-k*T*(2*A+B*T))==0
assert S.cancel(c*Q.subs(T,z)+12*k*W.subs(T,z))==0
print("clean receiving-polynomial explanation of the extra factor checked independently")

# The unchanged actual backward rows force the two exceptional omega forms.
for u,v in ((-a/2,[K.zero,K.one/2]),(-a*a/2,[K.zero,K.one/3])):
    h=Tail(K.zero)
    h.push(K.one,-K.one/2)
    h.push(a,u)
    p,q=h.gates()[0]
    assert q==v
    w=h.ratio(b)
    assert w==(-b/2 if u==-a/2 else -b*b/2)
print("linear and quadratic exceptional normalized ratio recurrences checked from the original two receivers")
