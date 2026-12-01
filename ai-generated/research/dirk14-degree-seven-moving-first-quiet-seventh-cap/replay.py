"""Two actual seventh outputs on the moving rank-four first-quiet family."""
from pathlib import Path
from runpy import run_path

from sympy import QQ, expand, symbols
from sympy.polys.fields import field

root=Path(__file__).resolve().parent.parent
f=run_path(str(root/"dirk14-degree-seven-moving-first-quiet/replay.py"))
F,r,w=field("r w",QQ)
m=f["fixture"](F,r,w)
P,t,Z,O=[m[k] for k in ("P","t","Z","O")]
J,ev,cdiv,K=[m[k] for k in ("J","ev","cdiv","K")]
Pi,M,theta,C5,R,h,k,z=[m[k]for k in ("Pi","M","theta","P5","R","hv","k","z")]
p=(t-w)*M-w*theta*Pi
mp=t*(t-w)*M
omega=cdiv(M*(R[1]-w*R[0]-K(p,4))-J(p),Pi)/(w*theta)
assert omega.degree()<=1
Q=cdiv(J(C5)+M*K(C5,5)-omega*C5,Pi)
U=cdiv(J(mp)+M*(K(mp,5)-R[2]+w*R[1]),Pi)
assert Q.degree()<=2 and U.degree()<=2
print("Exact affine guard-causal seventh diagonal, and both actual extra scalar/marked outputs reduced to quadratics.")

a,b,c=[Q.get((j,),Z)for j in (2,1,0)]
d,e,f=[U.get((j,),Z)for j in (2,1,0)]
res=(a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
B=w*w-5*w+5
G=5*r*r-5*r*w+w*w
N=3*r*w-5*r-2*w*w+3*w
D=5*r*w-10*r-3*w*w+5*w
E=15*r*r*w*w-60*r*r*w+50*r*r-20*r*w**3+75*r*w*w-60*r*w+6*w**4-20*w**3+15*w*w
assert 6*B*h[2]==r*G
assert 72*G*B*B*k==5*w*w*D
assert D*z==w*N and 6*E*h[4]==w**3*G
assert 5184*B*B*E**4*res==25*r*r*w**8*N*N*D*D
# Undivided common-root witness, also valid if the quadratic degree drops.
a,b,c,d,e,f,x=symbols("a b c d e f x")
assert expand((((a*f-c*d)**2-(a*e-b*d)*(b*f-c*e))
               .subs({c:-a*x*x-b*x,f:-d*x*x-e*x})))==0
print("Exact resultant numerator factors are original r,w,z or third-quotient guards; all denominator factors are live, with no leading-coefficient division.")

T=t*t*(t-w)**2
q=[cdiv(J(p0),T)for p0 in (C5,p,mp)]
assert all(v.degree()<=2 for v in q)
assert all(ev(p,u)==(u-w)*ev(M,u) and ev(mp,u)==u*ev(p,u)
           for u in (O,r,z))
assert (r-1)*(1-w)*(r-w)*h[1]*h[2]!=Z
assert C5.degree()==5
print("All three quiet primitive quotients span P2 by literal separated donor values; both quiet existing-label collisions are identified.")
