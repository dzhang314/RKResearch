"""Exact virtual evaluation and tap-independent contact gate; test the literal anchor."""
from fractions import Fraction
from hashlib import sha256
from os import environ
from pathlib import Path
import sys
import sympy as S

x,a,h,e,k,n,B,A = S.symbols("X a h e k n B A")
p=S.symbols("p:9")
old=S.symbols("K:9")
K9=x**9+sum(v*x**i for i,v in enumerate(old))
P=sum(v*x**i for i,v in enumerate(p))
Q=S.rem(x*P,K9,x)
assert S.expand(Q-x*P+p[8]*K9)==0
V=Q.subs(x,a)+k*S.Poly(Q,x).nth(8)
V0=a*(P.subs(x,a)+k*p[8])
want = k*p[7]-p[8]*(K9.subs(x,a)+k*(a+old[8]))
assert S.cancel(V-V0-want)==0
E,Z,u,v,w=S.symbols("E Z eta xi zeta")
H=[(u*E+v*Z)*h**i+w*Z*e**i for i in range(4)]
for j in (0,1):
    assert S.expand(H[j+2]-(h+e)*H[j+1]+h*e*H[j])==0
b=(1+2*a)/3
la,lb=S.symbols("la lb")
T=1-a
N=la*T*T/(2*lb*(1-b))
d3=la*((1-b)**3*T*T/(2*(1-b))-T**4/4)
assert S.cancel(d3+la*T**4/36)==0
R=S.symbols("M3")
nu=R/(lb*(1-b)*(b-a))
assert S.cancel(d3*(-nu/N)-T*R/6)==0
assert S.cancel(b+T/6-(1+a)/2)==0
print("literal virtual-evaluation leading pair, both high-tap recurrence steps, signed fourth-adjoint midpoint")

here = Path(__file__).resolve().parent
name = "erk12-f15-literal-feeder-nineteen-eleven"
home = here.parent / name
if not home.is_dir():
    home = Path(environ["RK_RESEARCH_DIR"]) / name
m = home / "MANIFEST.sha256"
assert sha256(m.read_bytes()).hexdigest() == (
    "b44940b31d8d8de31b0a4ecd0f7a83ef70f3161ecffebf4b5169c98e9db3a5fc"
)
for line in m.read_text().splitlines():
    digest, filename = line.split()
    assert sha256((home / filename).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(home))
from tableau import front,card,nz,zr,val,mul,I,Z,O,ar
from scalar import add,scale,prim,jacs

_,D,q,old,mu,U,LP=front()
a=U["a"];h=U["h"];e=U["e"];w=U["w"]
Cw=card(old,8)
K=U["K"]
R=mul([O,-O],[-a,O])
def mom(F):return I(mul(R,F),O,O)
rr=[]
for i in range(4):
    P=prim([Z]*i+K,O)
    rr.append(mom(add(P,scale(Cw,-val(P,w)))))
rr2=rr[2]-(h+e)*rr[1]+h*e*rr[0]
r0,r1,r2=[mom(F)for F in U["polyHi"]]
zr(r0);zr(r1)
zr(r2-rr2)
assert abs(rr2).lower()>ar("2e-7")
J5=val(jacs(O)[5],w)
assert abs(J5).lower()>ar(".0002")
print("protected literal-contact anchor: first tap-independent high gate",rr2.str(21))
print("protected literal-contact anchor: actual J5(w)",J5.str(21))
