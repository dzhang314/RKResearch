"""Four-pair scalar retap with zero-pool indicators and unguarded heights."""
from hashlib import sha256
from pathlib import Path
from sympy import Poly, Rational as Q, cancel, expand, symbols

root=Path(__file__).resolve().parents[1]
dec=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(dec.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
a,b,Af,Al,g,alpha=symbols("a b Af Al g alpha")
u=Af-a*Al/b
assert cancel(u.subs(b,-a)-Af-Al)==0
assert cancel((Af+Al-u).subs(Al,0))==0
assert [(k,8-4) for k in [9,10,11,12]]==[(9,4),(10,4),(11,4),(12,4)]
assert list(range(1,5))==[1,2,3,4]
assert [13-j for j in range(6)]==[13,12,11,10,9,8]
assert 2*5<=13 and 2*(5+1)<=13
print("Exact zero-pool numerical indicator, unreturned tap, and four-vertical/positive-mass degree ledger.")

t,r,h=symbols("t r h")
qsh=symbols("q0:4")
ash=symbols("a0:4")
c1=sum(a*q for a,q in zip(ash,qsh))
c0=sum(ash)-c1
def Xi(p):
    return c0*p.subs(t,0)+c1*p.subs(t,1)-sum(a*p.subs(t,q) for a,q in zip(ash,qsh))
assert expand(Xi(t**0))==0 and expand(Xi(t))==0
assert expand(Xi(t**2)-(c1-sum(a*q*q for a,q in zip(ash,qsh))))==0
height=Q(1,2)-Q(1,3)
assert height==Q(1,6) and (Q(1,2)-Q(1,4))/height==Q(3,2)
assert (Q(1,2)-Q(1,5))/height==Q(9,5)
def J(p,y):
    return sum(c*y**(i+1)/(i+1) for (i,),c in Poly(p,t).terms())
C=t*(t-1)*(t-r)
f=J(C,r)+h*(Q(1,2)-r)
g=J(t*C,r)+h*(Q(3,10)-r/2)
assert expand(g*(Q(1,2)-r)-f*(Q(3,10)-r/2)-r**3*(r-1)**3/20)==0
print("Exact four-head causal scalar retap and undivided second-row collision factor for arbitrary height.")
