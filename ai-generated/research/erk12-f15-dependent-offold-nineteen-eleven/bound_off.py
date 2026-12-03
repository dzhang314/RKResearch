"""Outward seven-equation proof at the literal off-old release epsilon=1/100."""
from itertools import combinations
from pathlib import Path
import json,sys
from off import P,geom,jacs,val
sys.path.insert(0,str(P))
import bound as B
sys.path.pop(0)
from flint import arb,fmpq_mat
B.N=7
J,O,Z,ar,rat=B.J,B.O,B.Z,B.ar,B.rat

def read(emit=False):
    c=json.loads(Path(__file__).with_name("root01.json").read_bytes())
    p=c["pivots"]
    assert p==[0,4,2,5,7,8,9] and c["eps"]==".01" and c["alpha"]==".1"
    ctr=list(map(rat,c["t"]+c["roots"]))
    rad=rat("1e-95")
    xx=[arb(r)for r in ctr]
    box=[arb(r,rad)if i in p else arb(r)for i,r in enumerate(ctr)]
    ds=ar(c["eps"]);alpha=ar(c["alpha"])
    def ff(values):
        v=list(map(J,values))
        for i,k in enumerate(p):v[k]=J(v[k].x,[arb(int(i==j))for j in range(7)])
        F,G=geom(v[:7],J(O),*v[7:],J(ds),J(alpha),True)
        return F[:3]+[F[5],G["nodal"],G["d3"],G["Cstar"]]
    A=ff(xx);D=ff(box)
    M=fmpq_mat([[r.mid().fmpq()for r in v.d]for v in A]).inv()
    dx=max(abs(sum(arb(M[i,j])*A[j].x for j in range(7))).upper()for i in range(7))
    con=max(sum(abs(arb(int(i==k))-sum(arb(M[i,j])*D[j].d[k]for j in range(7))).upper()
                for k in range(7))for i in range(7))
    assert M.det()!=0 and dx<ar("1e-120") and con<ar("1e-47") and dx<arb(rad)*(1-con)
    F,G=geom(box[:7],O,*box[7:],ds,alpha,True)
    assert all(0 in x for x in F[:3]+[F[5],G["nodal"],G["d3"],G["Cstar"]])
    assert all(0 not in F[i]for i in (3,4,6))
    guards=G["guards"]+B.original_front_guards(G)
    assert min(abs(p).lower()for p in guards)>ar("1e-10")
    ns=G["old"]+G["raw"][:2]+[O]
    assert min(abs(a-b).lower()for a,b in combinations(ns,2))>ar(".0093")
    assert all(0<p<1 for p in ns[1:-1])
    nzs=[G["e12"],val(G["K9"],G["raw"][0]),G["gamma"]-G["raw"][0]]
    assert all(0 not in p for p in nzs)
    G["z"]=box[9]
    G["Jw"]=val(jacs(O)[5],G["raw"][2])
    assert 0 not in G["Jw"]
    if emit:
        print("7 original equations, radius 1e-95, move <1e-120, contraction <1e-47")
        print("literal a=u+1/100, lambda_a=1/10, twelve labels separated >.0093 and all checked pivots >1e-10")
        print("effective mark gamma and signed off-old K9(a)",G["gamma"].str(19),nzs[-2].str(19))
        print("separate higher residuals",*[F[i].str(19)for i in (3,4,6)])
    return box[:7],G

if __name__=="__main__":read(True)
