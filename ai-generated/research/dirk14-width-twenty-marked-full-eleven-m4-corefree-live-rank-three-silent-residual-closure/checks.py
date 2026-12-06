"""Close the remaining silent nonendpoint residual of the pinned three-head mesh."""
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
S,A,M,s,x,z=[ns[k] for k in ("S","A","M","s","x","z")]
mesh,J,ideal_unit=ns["mesh"],ns["J"],ns["ideal_unit"]
P,X,o,U,V,N,W,hull=mesh(True)
R=lambda p:(N*J(p).exquo(X))%hull
f=X*V
Rf,RW,RXW=map(R,(f,W,X*W))
B=X*RW-RXW
Pc=(X*W)%f
assert Pc.degree()<=5 and Pc.eval(0)==0
# W_rho=Pc-rho W, as a scalar polynomial in X with rho fixed.
# Evaluate its clocked-mark primitive at the zero-base clock rho.
extra=R(X*Pc)-X*RXW
guard=A*M*x*(x-1)*S.prod(s-i for i in range(8))
ideal_unit([p.as_expr() for p in (Rf,B,RW-(X-o),extra)],guard,[A,M,s,x])
print("Live silent nonendpoint residual: clocked-mark ideal is [1]")
