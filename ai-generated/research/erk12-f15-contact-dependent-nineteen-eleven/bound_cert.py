"""Outward contraction for the original seven real equations."""
from itertools import combinations
from pathlib import Path
import json
import sys

from reduced import P, cubic, geom, val, jacs
sys.path.insert(0,str(P))
import bound as B
sys.path.pop(0)
from flint import arb, fmpq_mat

B.N=7
J,O,Z,ar,rat = B.J,B.O,B.Z,B.ar,B.rat

def read(emit=False):
    C=json.loads(Path(__file__).with_name("root4012.json").read_bytes())
    assert C["pivots"]==[0,4,2,5] and C["ord"]==[0,1,2]
    idx=C["pivots"]+[7,8,9]
    ctr=list(map(rat,C["t"]+C["roots"]))
    rad=rat("1e-95")
    U=[arb(c,rad)if i in idx else arb(c)for i,c in enumerate(ctr)]
    x=[arb(c) for c in ctr]

    def system(D):
        D=list(map(J,D))
        for i,j in enumerate(idx):
            D[j]=J(D[j].x,(arb(int(i==k))for k in range(7)))
        E,G=geom(D[:7],J(O),*D[7:],True)
        return E[:3]+[E[5],G["nodal"],G["d3"],G["Cstar"]]

    A=system(x);D=system(U)
    M=fmpq_mat([[q.mid().fmpq()for q in v.d]for v in A]).inv()
    assert M.det()!=0
    move=max(abs(sum(arb(M[i,j])*A[j].x for j in range(7))).upper()for i in range(7))
    con=max(sum(abs(arb(int(i==k))-sum(arb(M[i,j])*D[j].d[k]for j in range(7))).upper()
                for k in range(7))for i in range(7))
    assert move<ar("1e-121") and con<ar("1e-49") and move<arb(rad)*(1-con),(move.str(12),con.str(12))

    t=U[:7]
    E,G=geom(t,O,*U[7:],True)
    cub,cd=cubic(t,O)
    assert all(0 in val(cub,s) for s in U[7:])
    assert all(0 in x for x in E[:3]+[E[5],G["nodal"],G["d3"],G["Cstar"]])
    later=[E[3],E[4],E[6],*G["quartic"][:2]]
    assert all(0 not in k for k in later)

    ns=G["old"]+[G["raw"][1],O]
    gg=G["guards"]+B.original_front_guards(G)
    assert min(abs(p).lower()for p in gg)>ar("5e-7")
    assert min(abs(a-b).lower()for a,b in combinations(ns,2))>ar(".0185")
    assert abs(cd).lower()>ar("1e-17")
    assert 0 not in G["e12"]
    assert all(0<p<1 for p in ns[1:-1])
    assert 0 not in val(jacs(O)[5],G["raw"][2])
    th=G["theta"]
    ha=(12*th**2-45*th+40)/(15*(th-2)**2)
    assert 0 not in ha and 0 not in ha-1 and 0 not in ha-2/th
    if emit:
        print("seven original equations, radius 1e-95, outward move <1e-121, Lipschitz <1e-49")
        print("eleven scalar labels separated >.0185; min literal checked physical pivot >5e-7")
        print("real cubic scalar determinant",cd.str(19),"; roots",*[v.str(18) for v in U[7:]])
        print("remaining higher and quartic diagnostics",*[v.str(18) for v in later])
    G["z"]=U[9]
    G["Jw"]=val(jacs(O)[5],G["raw"][2])
    return t,G

if __name__=="__main__":read(True)
