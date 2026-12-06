"""Complete the visible zero-base mixed-pair before the dead fifth."""
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
import sys
mode=sys.argv[1]
assert mode in ("standard","direct")
name="dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-zero-base-chronology"
digest="68f65f19a2ea3b8bcb1ab78354ea33e4c78266545f379b7360e448d905e488b8"
here=Path(__file__).resolve().parent
roots=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
parent=next(Path(r)/name for r in roots if (Path(r)/name/"SHA256SUMS").is_file()
            and sha256((Path(r)/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
source=(parent/"checks.py").read_text()
prefix,sep,tail=source.partition("\nfor live in (False,True):\n")
assert sep and "ideal_unit(" in tail
ns={"__name__":"pinned_residual_constructor","__file__":str(parent/"checks.py")}
exec(compile(prefix,str(parent/"checks.py"),"exec"),ns)
S,A,M,x,z=[ns[k] for k in ("S","A","M","x","z")]
mesh,J,ideal_unit=ns["mesh"],ns["J"],ns["ideal_unit"]
P,X,o,U,V,N,W,hull=mesh(False)
assert hull==U and V==(X-o)*U
eq=lambda a,b=0: S.cancel(a-b)==0
assert eq(70*U.eval(1),A)
assert eq(70*U.eval(0),-4*A+M+8)
Wnum=W.mul_ground(A*M)
assert (N*Wnum-X.mul_ground(A*M))%U==P(0)
assert Wnum.exquo(X*(X-o)).degree()==3 and Wnum.exquo(X*(X-o)).LC()==58800
R=lambda p:(N*J(p).exquo(X))%U
f0=X*U; f=X*V
P0,P1=R(f0),R(X*f0)
assert eq(P0.nth(2),-(M+3)/44100) and P0.degree()<=2
# Regular affine ell: determinant of the two marked interpolant root equations.
G=W.exquo(X-o)
pc=[(G*X**j)%f0 for j in range(3)]
a=[R(p) for p in pc]
b=[R(X*p) for p in pc]
assert all(p.degree()<=4 and p.eval(0)==0 for p in pc)
d=(a[1]-X*a[0])*(b[2]-X*b[1])-(b[1]-X*b[0])*(a[2]-X*a[1])
guard=A*M*(4*A-M-8)*S.fraction(S.cancel(U.as_expr()))[0]
ideal_unit([P0.as_expr(),P1.as_expr(),d.as_expr()],guard,[A,M,x])
print("Regular nonconstant affine ell: guarded scalar/marked determinant ideal is [1]")
# Regular constant ell: M=-3, the cross uses residue-free grade-six inputs.
Q=lambda p:S.Poly(p,x,domain=S.QQ.frac_field(A))
special=lambda p:Q(p.as_expr().subs(M,-3))
us,vs,ws,rf,rw,rxw=[special(p) for p in (U,V,W,R(f),R(W),R(X*W))]
fs=Q(x)*vs
assert max(rf.degree(),rw.degree(),rxw.degree())<=2
B=Q(x)*rw-rxw
G2=J(J(ws))
cross=fs*(J(ws)*B-G2*rw)*B-(J(fs)*B-G2*rf)*(ws*B-G2)
assert eq(cross.as_expr(),-S.Rational(250,9)*x**4*(x-1)**4*us.as_expr()**2/A**2)
print("Regular constant ell: M=-3 has nonzero undivided sixth cross")
# One zero quadrature tap: three-node Gaussian rule for x dx.
r=S.symbols("r")
Q3=lambda p:S.Poly(p,x,domain=S.QQ.frac_field(r))
if mode=="standard":
    # Solve Gram for the monic cubic orthogonal to 1,x,x^2.
    H=S.Matrix(3,3,lambda i,j:S.Rational(1,i+j+2))
    v=H.inv()*S.Matrix([-S.Rational(1,i+5) for i in range(3)])
    U3=Q3(x**3+sum(v[j]*x**j for j in range(3)))
else:
    # Monic Jacobi cubic by Rodrigues differentiation.
    raw=S.diff(x**4*(1-x)**3,x,3)
    U3=Q3(S.cancel(raw/x)).monic()
assert U3==Q3(x**3-S.Rational(12,7)*x**2+S.Rational(6,7)*x-S.Rational(4,35))
assert all(sum(U3.nth(i)/S.Integer(i+j+2) for i in range(4))==0 for j in range(3))
if mode=="standard":
    N3=Q3(sum(U3.nth(j)*x**(j-k-1)/S.Integer(k+2) for j in range(1,4) for k in range(j)))
else:
    t=S.symbols("t")
    N3=Q3(S.integrate(S.cancel(t*(U3.as_expr().subs(x,t)-U3.as_expr())/(t-x)),(t,0,1)))
assert N3==Q3((42*x*x-44*x+9)/84)
f3=Q3(x*(x-r))*U3
a3=(N3*J(f3).exquo(Q3(x)))%U3
b3=(N3*J(Q3(x)*f3).exquo(Q3(x)))%U3
assert a3.degree()<=1 and b3.degree()<=2
cross3=S.cancel((J(f3)*b3-J(Q3(x)*f3)*a3).eval(r))
assert eq(cross3, r**3*(r-1)**2*35*U3.eval(r)/27011250)
print("Zero quadrature tap: inactive donor cross contradicts its distinct Gaussian hull")
