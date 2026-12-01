"""Exact raw one-zero prefix and supported scalar/mark identities."""
from hashlib import sha256
from pathlib import Path
from sympy import Matrix, Rational as Q, cancel, expand, symbols

root=Path(__file__).resolve().parents[1]
dec=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(dec.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
d,e,f,g,h,z,x,w,v,p,r,s= symbols("d e f g h z x w v p r s")
M=Matrix([[d,0,0],[e,0,0],[f,g,h]])
W=Matrix([0,w,v])
X=[z,0,x]
for j in range(6):
    inp=Matrix([W[i]*X[i]**j for i in range(3)])
    D=M*inp-Matrix([W[i]*X[i]**(j+1)/(j+1) for i in range(3)])
    assert D[0]==0 and D[1]==0
assert (M*Matrix([0,0,v]))[:2,0]==Matrix([0,0])
assert M[2,0]==f and M[1,0]==e  # literal later columns need not vanish
for n in (4,5,6):
    assert len(range(11,n+4,-1))==7-n
    assert (8-n)-2==6-n < 7-n
print("Exact raw first zero-weight and first live zero-origin coordinates, even with nonzero later column.")

live_scalar=M*Matrix([0,w*p,v*r])
live_mark=M*Matrix([0,h*p,z*r])
assert live_scalar[2]==g*w*p+h*v*r
assert live_mark[2]==g*h*p+h*z*r
q,y=symbols("q y")
T=y*y/(2*(y-q))
assert cancel(q*T+y*(y-T)-y*y/2)==0
assert expand(y**3/2-y**3/3)==y**3/6
a,b,Wf,Wl=symbols("a b Wf Wl")
assert cancel((Wf-a*Wl/b-Wf-Wl).subs(b,-a))==0
print("Exact supported live scalar/mark actions and nonzero first singleton tap at a zero-pooled off pair.")
