"""Build the literal strict rational F9 and its exact decoder."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from os import environ
import json
import sys
P=Path(__file__).resolve().parent
RESEARCH=Path(environ.get("RK_RESEARCH_DIR",P.parent))
OPEN=RESEARCH/"erk11-fourteen-joint-positive-shifts"/"opening.json"
DIGEST="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
def ev(p,x):
    z=F(0)
    for a in p[::-1]:z=x*z+a
    return z
def integral(p,x):
    return x*ev([a/F(i+1)for i,a in enumerate(p)],x)
def con(k):
    # P*(X) = X (2X-1) (10X²-11X+2).
    return [F(0),F(-2),F(15),F(-32),F(20)][k]
def make():
    bb=OPEN.read_bytes()
    assert sha256(bb).hexdigest()==DIGEST
    old=json.loads(bb)
    t=F(5,2)
    def read(v):
        n,d=[ev(list(map(F,p)),t)for p in v]
        assert d
        return n/d
    pp=[read(u)for u in old["pivots"]]
    assert pp and all(pp)
    A=[[read(u)/5 for u in row]for row in old["A"]]
    D=[[5**j*read(u)for u in row]for j,row in enumerate(old["Pi"])]
    ev1=[sum(line)for line in zip(*D,strict=True)]
    A.append([integral(row,F(1))for row in zip(*D,strict=True)])
    D=[[a-con(j)*v for a,v in zip(row,ev1,strict=True)]+[con(j)]
       for j,row in enumerate(D)]
    return A,D
def pack(A,D):
    return json.dumps({"A":[list(map(str,row))for row in A],
      "D":[list(map(str,row))for row in D]},separators=(",",":"))+"\n"
if __name__=="__main__":
    A,D=make();s=pack(A,D)
    if "--emit" in sys.argv:(P/"literal.json").write_text(s)
    else:assert s==(P/"literal.json").read_text()
    print("Exact rational strict 9-row bank from the guarded 8-row primitive decoder")
