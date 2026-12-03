"""Lift the original e/z and h moment-injectivity guards on the exact example."""
from pathlib import Path
from os import environ
from hashlib import sha256
import sys
import sympy as S
here=Path(__file__).resolve().parent
name="erk12-f14-active-h-actual-low-entrance"
src=here.parent/name
if not src.is_dir():src=Path(environ.get("RK_RESEARCH_DIR",here.parent))/name
m=(src/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="67998b37a0f7ec8a198f02c6dfa6ae67cda15a974b30778add7b3a1bbf49cd82"
for line in m.decode().splitlines():
    h,s=line.split()
    assert sha256((src/s).read_bytes()).hexdigest()==h
sys.path.insert(0,str(src))
from bound import read,ar
from formula import val,det
_,R=read()
x=S.symbols("X")
B=[]
for n in (5,6):
    p=S.Poly(S.jacobi(n,0,1,2*x-1),x).monic()
    B.append([ar(p.nth(i))for i in range(n+1)])
m=det(*[[val(p,t)for p in B]for t in [R["e"],R["z"]]])
assert abs(m)>ar("6.06e-7") and abs(R["dd"])>ar("3.50e-6")
g=val(R["Q"],R["h"])
assert abs(g)>ar(".000312")
print("actual X-weight e/z minor",m.str(19))
print("actual X(1-X)-weight e/z rank-2 minor and invisible Q(h)",R["dd"].str(19),g.str(19))
