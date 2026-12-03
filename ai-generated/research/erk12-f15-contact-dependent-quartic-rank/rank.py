"""Original fourth safe direction rank, with interval derivatives."""
import hashlib,json,itertools,sys
from pathlib import Path
from os import environ
from flint import arb,arb_mat
R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-contact-dependent-nineteen-eleven"
if not P.is_dir():
    P=Path(__file__).resolve().parent.parent/P.name
pin=(P/"MANIFEST.sha256").read_bytes()
assert hashlib.sha256(pin).hexdigest()=="804496f2f193ea01f3321e2dfe5c968cd3746a69565d5faba08c8c325ffe379b"
for line in pin.decode().splitlines():
    h,name=line.split()
    assert hashlib.sha256((P/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from bound_cert import B,J,ar,rat,O,Z,read
from reduced import geom
read()
c=json.loads((P/"root4012.json").read_bytes())
piv=c["pivots"]+[7,8,9]
free=[i for i in range(10) if i not in piv]
assert free==[1,3,6]
r=rat("1e-95")
U=[arb(rat(x),r)if i in piv else ar(x)for i,x in enumerate(c["t"]+c["roots"])]
B.N=10
t=[J(v,[arb(int(i==j))for j in range(10)])for i,v in enumerate(U)]
F,G=geom(t[:7],J(O),*t[7:],True)
sysF=F[:3]+[F[5],G["nodal"],G["d3"],G["Cstar"]]
fl=G["lam"]
T=[1-x for x in G["raw"]]
d4v=fl[1]*T[1]**4*G["tau"]*((G["raw"][1]-G["raw"][0])*G["v"][1])-sum(
    ll*s**5*v for ll,s,v in zip(fl[:3],T[:3],G["v"],strict=True))/5
mix=G["quartic"][3]+G["k0"]*G["quartic"][2]+d4v-G["e12"]*(13*G["l7"]/40-J(O)*13/9)-14*G["e13"]/45
Q=[*G["quartic"][:2],mix,F[3],F[4],F[6]]
L=["Q0","Q1","Qmixed","nuL2","H1","Hmixed"]
A=arb_mat([[v.d[i]for i in piv]for v in sysF])
S=arb_mat([[v.d[i]for i in free]for v in sysF])
ad=A.det()
assert 0 not in ad
X=A.solve(S)
D=arb_mat([[v.d[i]for i in free]for v in Q])-arb_mat([[v.d[i]for i in piv]for v in Q])*X
print("terminal coordinates a,y,theta; seven physical pivot determinant",ad.str(18))
for j,v in enumerate(Q):
    print(L[j],v.x.str(17),"derivative",*[D[j,i].str(17) for i in range(3)])
for i,j in itertools.combinations(range(3),2):
    d=D[0,i]*D[1,j]-D[1,i]*D[0,j]
    assert 0 not in d
    print("two safe quartic minors",free[i],free[j],d.str(19))
for j in range(2,6):
    d=arb_mat([[D[i,k] for k in range(3)] for i in (0,1,j)]).det()
    print("safe quartic plus",L[j],"minor",d.str(19),"live",0 not in d)
