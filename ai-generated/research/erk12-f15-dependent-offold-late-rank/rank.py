"""All six true late constraints, local rank along five real off-old freedoms."""
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from os import environ
import json,sys
from flint import arb,arb_mat
R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-dependent-offold-nineteen-eleven"
if not P.is_dir():P=Path(__file__).resolve().parent.parent/P.name
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="94bb4cde645f1963f7e5686c67c587f1bc2d05df9377ce635b6b70499a782fdf"
for line in pin.decode().splitlines():
    hh,nn=line.split()
    assert sha256((P/nn).read_bytes()).hexdigest()==hh
sys.path.insert(0,str(P))
from bound_off import B,read,J,rat,ar,O,Z
from off import geom,I,mul,prim,nodal
read()
r=json.loads((P/"root01.json").read_bytes())
c=r["t"]+r["roots"]+[r["eps"],r["alpha"]]
pv=r["pivots"]
fr=[i for i in range(12)if i not in pv]
rad=rat("1e-95")
U=[arb(rat(a),rad)if j in pv else ar(a)for j,a in enumerate(c)]
B.N=12
V=[J(v,[arb(int(i==j))for j in range(12)])for i,v in enumerate(U)]
def fields(t,o):
    F,G=geom(t[:7],o,*t[7:10],t[10],t[11],True)
    a,b,w,_=G["raw"]
    h,e,z=t[7:10]
    P=mul(G["K5"],nodal([h,e]))
    u=z+w-G["gamma"]
    H=mul(P,[-u,o])
    W=mul(G["K9"],nodal([a,b,o]))
    N4=nodal(G["raw"])
    Qs=I(mul(N4,prim(H,o)),o,o)+I([o*0]+W,o,o)/5+(12*o-a+12*b-9*G["gamma"]-5*w)*G["e12"]/45
    return F[:3]+[F[5],G["nodal"],G["d3"],G["Cstar"]],G["quartic"][:2]+[Qs,F[3],F[4],F[6]],G
F,Q,G=fields(V,J(O))
pivot=arb_mat([[q.d[k]for k in pv]for q in F])
free=arb_mat([[q.d[k]for k in fr]for q in F])
pd=pivot.det()
assert 0 not in pd
X=pivot.solve(free)
D=arb_mat([[q.d[k]for k in fr]for q in Q])-arb_mat([[q.d[k]for k in pv]for q in Q])*X
names=["Q0","Q1","Qscalar","nuL2","H1","Hmixed"]
print("exact off-old seven-pivot det",pd.str(17),"; independent free u,y,theta,epsilon,lambda_a")
for j,s in enumerate(names):
    print(s,Q[j].x.str(17),"grad",*[D[j,i].str(13)for i in range(5)])
for j in range(6):
    dd=arb_mat([[D[i,k]for k in range(5)]for i in range(6)if i!=j]).det()
    assert 0 not in dd
    print("omit",names[j],"five gate determinant",dd.str(19))
