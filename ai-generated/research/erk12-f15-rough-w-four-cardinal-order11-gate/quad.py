"""Exact real quadratic-safe gate and three original low equations at a regular fibre."""
import json
from os import environ
from pathlib import Path
from hashlib import sha256
from flint import arb,fmpq_mat
import sys

P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
Q=R/"erk12-f15-rough-w-four-cardinal-nineteen-ten"
if not Q.exists():Q=P.parent/Q.name
m=(Q/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="0c5e43df071bbe29b78deb2e73bf73acdcdb93a93b848324951291b5313a36bc"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((Q/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(Q))
import tableau
from rough import eq,c2quad,c2root,I,mul,val,nodal,card
from bound import rat,ar,Z,O,J,original_front_guards
from rooted import graft,multi,phi_stage,phi_vec,key,density
sys.path.pop(0)

def read(emit=False):
    from itertools import combinations
    q=json.loads((P/"root_quad_low.json").read_bytes())
    c=list(map(rat,q["center"]))
    piv=q["pivots"];sign=q["branch"]
    assert piv==[0,9,2] and sign==1
    r=rat("1e-99")
    C=[arb(v)for v in c]; U=[arb(v,r)if i in piv else arb(v)for i,v in enumerate(c)]
    def aux(t):
        x=list(map(J,t))
        for i,j in enumerate(piv):x[j]=J(t[j],(arb(int(i==k))for k in range(3)))
        dp,_=c2root(x,J(O),sign)
        return eq(x+[dp],J(O))[:3]
    A=aux(C);B=aux(U)
    M=fmpq_mat([[v.mid().fmpq()for v in t.d]for t in A]).inv()
    assert M.det()!=0
    move=max(abs(sum(arb(M[i,j])*A[j].x for j in range(3))).upper()for i in range(3))
    con=max(sum(abs(arb(int(i==k))-sum(arb(M[i,j])*B[j].d[k]for j in range(3))).upper()
                for k in range(3))for i in range(3))
    assert move<ar("1e-132") and con<ar("1e-54") and move<arb(r)*(1-con)
    dp,dis=c2root(U,O,sign)
    PP,g=c2quad(U,O,True)
    assert dis>0 and 0 not in PP[0] and 0 not in dp
    assert 0 in (PP[0]*dp+PP[1])*dp+PP[2]
    F,G=eq(U+[dp],O,True)
    assert all(0 in v for v in F[:4])
    assert all(0 not in v for v in F[4:])
    assert min(abs(v).lower()for v in G["guards"]+original_front_guards(G))>ar("1e-9")
    assert abs(G["guards"][3]).lower()>ar("9.9e-6")
    assert abs(G["guards"][5]).lower()>ar("1.9e-7")
    assert abs(G["guards"][6]).lower()>ar("8.3e-8")
    nodes=G["old"]+G["raw"][:2]+[O]
    assert all(0<v<1 for v in nodes[1:-1])
    assert min(abs(a-b).lower()for a,b in combinations(nodes,2))>ar(".0046")
    if emit:
        print("actual original three low equations and quadratic safe gate; radius 1e-99")
        print("discriminant",dis.str(17),"release",dp.str(17),"; original regular x/y, z/w and triple pivots",
              *[G["guards"][i].str(15)for i in (3,5,6)])
        print("all four next original order-eleven gates separated",*[v.str(18)for v in F[4:]])
    return U+[dp],G

if __name__=="__main__":read(True)
