"""Exact terminal cardinal, continuous adjoint and pinned genuine whole-H veto."""
from hashlib import sha256
from pathlib import Path
import os,runpy
import sympy as S
Q=S.Rational
eq=lambda a,b=0:S.cancel(a-b)==0
X,Y,p,t,r,lam,qq=S.symbols("X Y p t r lam q")
qr=Y*(Y-p)*(Y-t)/(r*(r-p)*(r-t))
assert eq(qr.subs(Y,p)) and eq(qr.subs(Y,t)) and eq(qr.subs(Y,r),1)
I,H,J=S.symbols("I H J")
# The actual absent original coefficient is I+H-J; the residual is -I+J.
assert eq((-I+J)-H,-(I+H-J))
s0,s1,s2=S.symbols("p_spike t_spike r_spike")
assert eq(s0*qr.subs(Y,p)+s1*qr.subs(Y,t)+s2*qr.subs(Y,r),s2)
g=132*X**5-330*X**4+300*X**3-120*X*X+20*X-1
assert g.subs(X,1)==1
K=lambda t:t*(t-1)
for j in range(5):
    assert S.integrate(X*(1-X)*g*X**j,(X,0,1))==0
for i in range(4):
    h=K(X)*X**i
    Ih=X**(i+3)/Q(i+3)-X**(i+2)/Q(i+2)
    Hh=Ih-X*g*Ih.subs(X,1)
    assert Hh.subs(X,0)==Hh.subs(X,1)==0
    for j in range(1,6):
        a=S.integrate(h*(1-X)**(j+1)/Q(j+1),(X,0,1))
        b=S.integrate(Hh*(1-X)**j,(X,0,1))
        assert a==b
        assert S.degree(h*(1-X)**(j+1),X)<=11 and S.degree(Hh*(1-X)**j,X)<=11
assert eq(lam*qq*qr.subs(Y,r),lam*qq)
print("globally missing old r column; only r survives the original three spikes on q_r")
print("original degree-eleven quadrature and exact continuous Jacobi/Fubini agreement on all H and YP4 monomials")
base=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
p0=base/"erk12-twenty-f8-dense-five-zero-rank"/"verify.py"
assert sha256(p0.read_bytes()).hexdigest()=="5cab9100010a2b578f1fb129e992ea6cdd36aebd40fefd630aa58b562a730f5d"
runpy.run_path(str(p0))
