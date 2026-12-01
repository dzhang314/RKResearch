"""Exact support and moment reduction for a genuine first-quiet row."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
from sympy import Matrix, Poly, Rational as Q, expand, symbols

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    m=run_path(str(root/"dirk14-eight-old-diffuse-d2-separated-five-cap/replay.py"))
p0,q0,mu,nu,t=[m[k]for k in ("p0","q0","mu","nu","t")]
O,r,z,w,ev,theta,A,B,D=[m[k]for k in ("O","r","z","w","ev","theta","A","B","D")]
e=q0*mu-p0*nu
const=-theta*D**2/(60*A*B)
assert e==const*t**3*(t-1)*(t-r)*(t-z)*(t-w)**3
for x in (O,r,z):
    h=m["ev"](m["L"],x)
    assert h*ev(mu,x)==ev(p0,x) and h*ev(nu,x)==ev(q0,x)
for x,u,v in ((O,r,z),(r,O,z),(z,O,r)):
    assert ev(e.diff(t),x)==const*x**3*(x-u)*(x-v)*(x-w)**3
assert m["L1"]==t*m["L"]-theta*m["P5"]
print("Canonical true fifth determinant: three simple earlier proper roots, and the marked interpolation used at each.")

x,w,a,b,c,k,d,e,f=symbols("x w a b c k d e f")
H=(a*x+b*x*x+c*x**3)/6
P=x**3+d*x*x+e*x+f
J=lambda p:sum(q*x**(j+1)/(j+1)for (j,),q in Poly(p,x).terms())
at=lambda p:expand(p.subs(x,w))
Pi=(x-w)*P
L=H+k*x*P
M=H+k*w*P
P5=x*Pi
assert expand(L-k*Pi-M)==0
assert at(J(J(L))-J(J(H))+k*J(P5))==0
assert at(J(J(x*M))-J(J(x*H))+w*k*J(P5))==0
assert at(360*J(J(H)))-expand(w**3*(10*a+5*b*w+3*c*w*w))==0
assert at(360*J(J(x*H)))-expand(w**4*(5*a+3*b*w+2*c*w*w))==0
assert Matrix([[10,5],[5,3]]).det()==5
af,bwf=Matrix([[10,5],[5,3]]).inv()*Matrix([-3*c*w*w,-2*c*w*w])
assert expand(af-c*w*w/5)==0 and expand(bwf+c*w*w)==0
assert expand(5*(af+bwf/w+c)-c*(w*w-5*w+5))==0
print("All actual repeat-fourth moment possibilities reduce to b=-cw, a=cw^2/5, with the original normalization.")

s,ww,u,v=symbols("self clock height_delta mark_delta")
for n in (1,2,3):
    assert Q(1,n+1)!=Q(1,n+2)
    assert expand(ww*((n+1)*(s*u-u*ww/(n+1))-(n+2)*(s*u-u*ww/(n+2)))+s*u*ww)==0
print("The k=0 monomial branch needs two unequal self taps for any nonzero-clock height change.")
