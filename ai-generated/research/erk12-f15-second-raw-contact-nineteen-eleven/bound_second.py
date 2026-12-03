"""Outward five original equations for the true second-raw contact."""
from itertools import combinations
from pathlib import Path
import json,sys
from second import P,geom,entrance,val
sys.path.insert(0,str(P))
import bound as B
sys.path.pop(0)
from flint import arb,fmpq_mat
B.N=5
O,Z,J,ar,rat=B.O,B.Z,B.J,B.ar,B.rat

def read(emit=False):
    q=json.loads(Path(__file__).with_name("candidate.json").read_bytes())
    pv=q["pivots"]+[8,9]
    assert pv==[0,2,3,8,9]
    ct=list(map(rat,q["t"]+q["pair"]))
    rad=rat("1e-95")
    C=[arb(v)for v in ct]
    U=[arb(v,rad)if i in pv else arb(v)for i,v in enumerate(ct)]
    def eval(v):
        v=list(map(J,v))
        for i,k in enumerate(pv):v[k]=J(v[k].x,[arb(int(i==j))for j in range(5)])
        F,G=geom(v[:8],J(O),*v[8:],True)
        return F+[G["nodal"],G["Cstar"]]
    A=eval(C);D=eval(U)
    M=fmpq_mat([[v.mid().fmpq()for v in w.d]for w in A]).inv()
    dx=max(abs(sum(arb(M[i,j])*A[j].x for j in range(5))).upper()for i in range(5))
    con=max(sum(abs(arb(int(i==k))-sum(arb(M[i,j])*D[j].d[k]for j in range(5))).upper()
                for k in range(5))for i in range(5))
    assert M.det()!=0 and dx<ar("1e-118") and con<ar("1e-45") and dx<arb(rad)*(1-con)
    F,G=geom(U[:8],O,*U[8:],True)
    assert all(0 in v for v in F+[G["nodal"],G["Cstar"],G["rawF0"],G["rawF1"],G["mixed"]])
    qq,dd=entrance(U[:8],O)
    assert all(0 in val(qq,v)for v in U[8:])
    assert abs(dd).lower()>ar("1e-11")
    ns=G["old"]+G["raw"][:1]+[O]
    assert min(abs(x-y).lower()for x,y in combinations(ns,2))>ar(".0112")
    assert min(abs(f).lower()for f in G["guard"]+B.original_front_guards(G))>ar("5e-8")
    assert 0 not in G["Jw"]
    assert abs(G["mark"]-G["eff"]).lower()>ar(".38")
    if emit:
        print("five original equations; checked radius 1e-95, move <1e-118, contraction <1e-45")
        print("eleven distinct actual labels >.0112, true physical pivots >5e-8, quadratic determinant",dd.str(19))
        print("paid independent lower chart mark versus true next effective coefficient",G["mark"].str(19),G["eff"].str(19))
    return U[:8],G

if __name__=="__main__":read(True)
