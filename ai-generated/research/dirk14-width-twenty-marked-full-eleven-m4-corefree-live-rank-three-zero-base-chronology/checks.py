"""Exact residual gate using the pinned three-head donor mesh."""
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
import sys
import sympy as S
mode=sys.argv[1]
assert mode in ("standard","direct")
name="dirk14-fourteen-live-three-mask-zero-clean-complete"
digest="2f898cffaaf56c549f871b379ca2ef83bcb60a2d55d995fcf68f34cc12c8f640"
here=Path(__file__).resolve().parent
roots=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
parent=next(Path(r)/name for r in roots if (Path(r)/name/"SHA256SUMS").is_file()
            and sha256((Path(r)/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
# Reuse the exact, manifest-pinned symbolic donor mesh and both
# independent primitive modes. Do not rerun its unrelated end gates.
source=(parent/"checks.py").read_text()
prefix,sep,tail=source.partition("\ndonor_gate(False)\n")
assert sep and "donor_gate(True)" in tail
ns={"__name__":"pinned_donor_mesh"}
exec(compile(prefix,str(parent/"checks.py"),"exec"),ns)
A,M,s,x,z=[ns[k] for k in ("A","M","s","x","z")]
mesh,J=ns["mesh"],ns["J"]

def ideal_unit(es,guard,pars):
    Gd=S.Poly(guard,*pars,domain=S.QQ)
    eqs=[]
    for e in es:
        n,d=S.fraction(S.cancel(e))
        for fac,_ in S.factor_list(S.Poly(d,*pars,domain=S.QQ))[1]:
            assert Gd.rem(fac).is_zero
        eqs.append(n)
    eqs.append(z*guard-1)
    G=S.groebner(eqs,z,*pars,order="grevlex",domain=S.QQ)
    assert list(G)==[1]

for live in (False,True):
    P,X,o,U,V,N,W,hull=mesh(live)
    R=lambda p:(N*J(p).exquo(X))%hull
    f0=X*U; f=X*V
    Rf,R0,RW,RXW=map(R,(f,f0,W,X*W))
    B=X*RW-RXW
    assert R0.degree()<=2 and max(Rf.degree(),RW.degree(),RXW.degree())<=3
    pars=[A,M]+([s] if live else [])
    guard=A*M*(S.prod(s-i for i in range(8)) if live else 1)
    for branch in (R0,RW-(X-o)):
        g0=guard*S.fraction(S.cancel(U.eval(0)))[0]
        ideal_unit([p.eval(0) for p in (Rf,B,branch)],g0,pars)
    print(("Live" if live else "Dead")+" fifth: origin residual impossible in both commutator branches")
    ideal_unit([p.as_expr() for p in (Rf,B,R0)],guard*x*(x-1),pars+[x])
    print(("Live" if live else "Dead")+" fifth: nonendpoint residual zero-R0 branch impossible")
    if not live:
        ideal_unit([p.as_expr() for p in (Rf,B,RW-(X-o))],guard*x*(x-1),pars+[x])
        print("Dead fifth: nonendpoint residual other commutator branch impossible")
