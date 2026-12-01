"""Exact scalar factor in the three-pair causal retap."""
from pathlib import Path
from hashlib import sha256
from sympy import Poly, Rational as Q, cancel, expand, symbols

root=Path(__file__).resolve().parents[1]
dec=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(dec.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
t,r=symbols("t r")
def J(p,x):
    return sum(a*x**(i+1)/(i+1) for (i,),a in Poly(p,t).terms())

C3=t*(t-1)*(t-r)
v=Q(1,2)-Q(1,3)
assert v==Q(1,6)
assert (Q(1,2)-Q(1,4))/v==Q(3,2)
assert (Q(1,2)-Q(1,5))/v==Q(9,5)
assert expand(J(C3,r)-r**3*(2-r)/12)==0
assert J(C3,r).subs(r,Q(1,2))!=0
h=r**3*(2-r)/(6*(2*r-1))
assert cancel(J(C3,r)+h*(Q(1,2)-r))==0
assert expand(J(t*C3,r)-r**4*(5-3*r)/60)==0
assert cancel(J(t*C3,r)+h*(Q(3,10)-r/2)+r**3*(r-1)**3/(10*(2*r-1)))==0
print("Exact true second proper row: live half-clock guard and nonzero cubic collision factor.")

ss=symbols("s0:3")
aa=symbols("a0:3")
c1=sum(a*s for a,s in zip(aa,ss))
c0=sum(aa)-c1
def Xi(p):
    return c0*p.subs(t,0)+c1*p.subs(t,1)-sum(a*p.subs(t,s) for a,s in zip(aa,ss))
assert expand(Xi(t**0))==0 and expand(Xi(t))==0
assert expand(Xi(t*t-t)-Xi(t*t))==0
assert expand(Xi(t*t)-(c1-sum(a*s*s for a,s in zip(aa,ss))))==0
assert (t*t-t).subs(t,0)==0 and (t*t-t).subs(t,1)==0
assert [(m,8-(m-5)) for m in (9,10)]==[(9,4),(10,3)]
assert [13-j for j in range(5)]==[13,12,11,10,9]
print("Exact three-head scalar retap, zero-pool two-point hull, and true five-site grade budget.")
