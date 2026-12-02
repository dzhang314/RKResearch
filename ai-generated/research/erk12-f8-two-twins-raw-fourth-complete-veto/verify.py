"""Exact completion of both rank-one fifth leaves and the zero quartic case."""
from pathlib import Path
from hashlib import sha256
import os,runpy
import sympy as S

root=Path(os.environ.get("RK_TWIN_REGULAR",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-twins-ten-scalar-regular-veto")))
f=root/"verify.py"
assert sha256(f.read_bytes()).hexdigest()=="8711eee9158181320ed4e36c81c1812f512fe0a4cdfea489f5ede4b8cfa8c67b"
v=runpy.run_path(f)
Y,s,b,D,D2,Pstar=(v[x]for x in ("Y","s","b","D","D2","Pstar"))
eq=v["eq"]
g=v["iv"](v["Qa"])
C=v["interp"](v["E"],[a*g.eval(y)for a,y in zip(v["G"],v["E"])])
assert eq(C.nth(2),-2*b*(s-1)*(b*s*(s-2)+2*s-1)/(5*D2))
b0=(1-2*s)/(s*(s-2))
p1=s*s-4*s+1;p2=5*s*s-14*s+5
assert eq(D.subs(b,b0),-3*(s-1)**2*p1/(s*(s-2)**2))
assert eq(D2.subs(b,b0),-3*(s-1)**2*p2/(s*(s-2)**2))
assert eq(Pstar.subs(b,b0),-6*(s-1)**3*p1*p2/(s*s*(s-2)**3))
print("regular rank-one fifth deficiency: actual affine target forces b0; pure t slope is then live")

I=lambda P:S.integrate(P,Y)
PA=Y*(Y-1)*(Y-s)
JA=I(PA)
KA=I(Y*PA)
q=p2
u=4*s/(1+s)
b=(3-5*s)/(3*s-5)
alpha=b/s**2
PB=Y*((Y-s)+(1-Y)/(s*alpha))/(1-s)
# Exact common-zero equations including the singular actual N(u)=0.
z=S.symbols("z")
R=S.cancel(4*JA/Y**2*60/1-5*KA/Y**3*60/1)
assert eq(R,-5*(1+s)*Y+20*s)
assert eq((JA/Y**2).subs(Y,u),-s*q/(6*(s+1)**2))
assert eq(I(PB).subs(Y,u),0)
P0=S.cancel(PB-PB.subs(Y,u)/PA.subs(Y,u)*PA)
PU=(Y-u)*PA
L=lambda H:((Y-s)*H.subs(Y,1)+(1-Y)*alpha*H.subs(Y,s))/(1-s)
V,U=I(P0),I(PU)
for p in (V,U):
    n,d=S.fraction(S.cancel(p.subs(Y,u)))
    assert S.rem(n,q,s)==0 and S.gcd(d,q)==1
for p in (P0,PU):
    assert eq(p.subs(Y,u),0)
E=S.Poly(S.expand(L(V)*U-L(U)*V),Y)
p,d=S.fraction(S.factor(E.nth(6)))
assert E.degree()==6 and S.resultant(p,q,s)==921600
assert S.gcd(d,q)==1
for p in (s,s-1,s+1,s-3,3*s-5,3*s-1,5*s-3):
    assert S.gcd(p,q)==1
print("old H(u)=0: exact double-u degree-six gate, nonzero leading resultant 921600")

K=Y*(Y-1)*(Y-S.Rational(1,2))
assert eq(I(K),Y*Y*(Y-1)**2/4)
assert eq(JA.subs(Y,1),(2*s-1)/12)
assert eq(JA.subs(Y,s),s**3*(2-s)/12)
print("zero quartic: original two signed primitive contacts cannot both vanish")
