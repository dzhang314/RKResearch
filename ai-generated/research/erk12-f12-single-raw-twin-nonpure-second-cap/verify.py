"""Pooled-live and pooled-zero exact twin identities and true mode visibility."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for l in here.joinpath("prior.sha256").read_text().splitlines():
    h,n=l.split()
    p=here.parent/n
    if not p.is_dir():p=R/n
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for q in m.decode().splitlines():
        v,f=q.split()
        assert sha256((p/f).read_bytes()).hexdigest()==v

X,Y,r=S.symbols("X Y r")
N0=X**5+sum(a*X**i for i,a in enumerate(S.symbols("n0:5")))
N=(X-r)*N0
Q=sum(a*X**i for i,a in enumerate(S.symbols("q0:6")))
B=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),Y)
assert S.expand(B.nth(5)-Q)==0
A0=S.cancel((N0-N0.subs(X,Y))/(X-Y))
A=S.cancel((N-N.subs(X,Y))/(X-Y))
assert S.expand(A-(Y-r)*A0-N0)==0
assert S.expand(N0.subs(X,Y)*A-N.subs(X,Y)*A0-N0.subs(X,Y)*N0)==0
assert S.expand((N.subs(X,r)))==0
print("true six-scalar Bezout top coefficient and exact repeated-node subtraction, including zero scalar mass")

Lm,Lp,um,up,dm,dp,vm,vp,k,P,d=S.symbols("Lm Lp um up dm dp vm vp k P d")
Lam=Lm+Lp
assert S.cancel(dm*um+dp*up-(dm+dp)*(Lm*um+Lp*up)/Lam-
                (Lp*dm-Lm*dp)*(um-up)/Lam)==0
assert S.expand((Lm*um+Lp*up).subs(Lp,-Lm)-Lm*(um-up))==0
assert S.cancel(vm*um+vp*up-k*(dm*um+dp*up)-(vm-k*dm)*(um-up)-(vm+vp-k*(dm+dp))*up)==0
print("both genuinely separated physical repeats and arbitrary-covector anti residual")

I=lambda p:sum(u/(i+1)for (i,),u in S.Poly(p,X).terms())
J5=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
V,rem=S.div(J5,X-r,X)
assert S.rem(S.expand(I(X*(1-X)*V**2)-V.subs(X,r)*I(X*(1-X)*V)),J5.subs(X,r),r)==0
assert I(X*J5)*J5.subs(X,1)==I(X*J5**2)>0
print("positive Gaussian nonzero factor at any true repeated root and terminal moment constant")

labels=list(S.symbols("t1:4"));u=list(S.symbols("u1:4"))
M=S.Matrix([[t**k*v for t,v in zip(labels,u,strict=True)]for k in range(3)])
assert S.factor(M.det()-S.prod(u)*S.prod(b-a for i,a in enumerate(labels)for b in labels[i+1:]))==0
b,v,w=S.symbols("b v w")
assert S.expand(w*(b*b/2+v)-v*(b*b/2+w)-b*b*(w-v)/2)==0
print("three actual mark rows see every later distinct live-ratio tap; scaled T-read enforces equal twin ratios")
