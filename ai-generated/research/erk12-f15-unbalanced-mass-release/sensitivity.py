"""Outward actual raw-b mass derivative on the eight-equation real branch."""
from pathlib import Path
from os import environ
from hashlib import sha256
from flint import arb_mat
import sys

P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
Q=R/"erk12-f15-unbalanced-two-feed-nineteen-ten"
if not Q.exists():Q=P.parent/Q.name
m=(Q/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="75ca6466213db2f56b12625ada7abbd387000f07a643f4aabfdc1739c4467db2"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((Q/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(Q))
import bound as bd
from moving import eq
sys.path.pop(0)

def run():
    U,G=bd.read()
    bd.N=9
    A=bd.lift(U+[bd.O/11])
    F,H=eq(A[:-2],bd.J(bd.O),A[-2],True,True,A[-1])
    J=arb_mat([list(v.d[:8])for v in F])
    D=arb_mat([[-v.d[8]]for v in F])
    det=J.det()
    assert 0 not in det
    v=J.solve(D)
    d=[v[j,0]for j in range(8)]+[bd.O]
    C4=H["next"][0]
    slope=sum(u*v0 for u,v0 in zip(C4.d,d,strict=True))
    assert bd.ar("7.72e-10")<slope<bd.ar("7.73e-10")
    assert bd.ar("-.011")<d[7]<bd.ar("-.010")
    gap=H["b"]-H["h"]
    slope_gap=sum(u*v0 for u,v0 in zip(gap.d,d,strict=True))
    assert bd.ar("-.00186")<slope_gap<bd.ar("-.00185")
    print("true old/eight-gate implicit branch, exact center m_b=1/11; J determinant",det.str(20))
    print("d actual C4 / d m_b",slope.str(20),"; d tau / d m_b",d[7].str(20))
    print("true physical gap derivative d(b-h)/d m_b",slope_gap.str(20))
    print("not a C4 root or an interval-wide no-root claim")

if __name__=="__main__":run()
