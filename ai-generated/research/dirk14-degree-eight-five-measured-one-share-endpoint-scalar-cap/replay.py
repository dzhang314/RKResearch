from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import combinations
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-five-measured-one-share-off-repeat-scalar-cap"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="1d401ad6229c67f119e2ec008639c7b7612743a347ebb2d09e9ed06217075124"
out=StringIO()
with redirect_stdout(out):
    a=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,old,hull,det3=[a[k]for k in ("bb","Z","O","old","hull","det3")]
assert old[0]==O
nodes=old+[Z,2*O,4*O]
assert all(abs(x-y).lower()>bb(".01")for x,y in combinations(nodes,2))
H=hull(nodes)
m=[sum((a/(k+j+1)for k,a in enumerate(H)),start=Z)for j in range(6)]
R=[m[j:j+3]for j in range(4)]
D=[det3([R[j]for j in J])for J in combinations(range(4),3)]
bounds=[("8.697e-16","8.698e-16"),("8.174e-16","8.175e-16"),
        ("1.227e-15","1.228e-15"),("-3.022e-16","-3.021e-16")]
assert all(bb(l)<d<bb(u)for d,(l,u) in zip(D,bounds,strict=True))
print("The prescribed hull at the actual measured endpoint has four strictly live scalar minors.")
