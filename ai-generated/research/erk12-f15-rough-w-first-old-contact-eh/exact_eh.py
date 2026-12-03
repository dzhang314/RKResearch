"""Actual original contact 5D contraction, with no off-contact derivative or normalization."""
import json
from itertools import combinations
from pathlib import Path
from flint import arb,fmpq_mat
from dep import bd, eq

P=Path(__file__).resolve().parent
idx=[0,1,2,4,5]
def read(emit=False):
    q=json.loads((P/"root_contact_eh.json").read_bytes())
    c=list(map(bd.rat,q["center"]))
    p=q["pivots"]
    assert p==[0,1,2,7,3]
    assert c[-1]==0
    bd.N=5
    r=bd.rat("1e-101")
    C=[arb(v)for v in c]; U=[arb(v,r)if j in p else arb(v)for j,v in enumerate(c)]
    def a(t):
        v=list(map(bd.J,t))
        for i,j in enumerate(p):v[j]=bd.J(t[j],(arb(int(i==k))for k in range(5)))
        f=eq(v,bd.J(bd.O))
        return [f[i]for i in idx]
    X=a(C);Y=a(U)
    K=fmpq_mat([[u.mid().fmpq()for u in g.d]for g in X]).inv()
    assert K.det()!=0
    move=max(abs(sum(arb(K[i,j])*X[j].x for j in range(5))).upper()for i in range(5))
    L=max(sum(abs(arb(int(i==l))-sum(arb(K[i,j])*Y[j].d[l]for j in range(5))).upper()
              for l in range(5))for i in range(5))
    ar=bd.ar
    assert move<ar("1e-139") and L<ar("1e-58") and move<arb(r)*(1-L),(move.str(12),L.str(12))
    E,G=eq(U,bd.O,True)
    assert all(0 in v for v in E[:6])
    assert all(0 not in v for v in E[6:])
    gd=G["guards"]+bd.original_front_guards(G)+[G["dz"],G["dh"]]
    assert min(abs(t).lower()for t in gd)>ar("5e-11")
    ns=G["old"]+[G["raw"][1],bd.O]
    gap=min(abs(a-b).lower()for a,b in combinations(ns,2))
    assert gap>ar(".0139")
    assert all(0<v<1 for v in ns[1:-1])
    if emit:
        print("five original contact equations at exact real root; radius 1e-101, move < 1e-139, Lipschitz <1e-58")
        print("exact physical old-u contact/nodal and safe affine, scalar gap >.0139; all physical pivots >5e-11")
        print("actual causal z/release and original normalized paired separation",
              G["z"].str(18),G["dp"].str(18),G["detpair"].str(18))
        print("two remaining original gates H*,d3",*[v.str(19)for v in E[6:]])
    return U,G

if __name__=="__main__":read(True)
