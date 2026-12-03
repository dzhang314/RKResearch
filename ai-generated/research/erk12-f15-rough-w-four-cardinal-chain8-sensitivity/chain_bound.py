"""Certified original low+safe+E2 root, with a healthy actual chain."""
import json
from itertools import combinations
from pathlib import Path
from flint import arb, fmpq_mat
from sensitive import G,early_p8,bd
from rough import eq,c2root
from no_tap import simple

P=Path(__file__).resolve().parent
def read(emit=False):
    q=json.loads((P/"chain_root.json").read_bytes())
    c=list(map(bd.rat,q["center"]))
    piv=q["pivots"];sign=q["branch"]
    assert piv==[0,8,2,9] and sign==1
    bd.N=4
    r=bd.rat("1e-98")
    C=[arb(v)for v in c]
    U=[arb(v,r)if i in piv else arb(v)for i,v in enumerate(c)]
    def aux(t):
        x=list(map(bd.J,t))
        for i,j in enumerate(piv):x[j]=bd.J(t[j],(arb(int(i==k))for k in range(4)))
        o=bd.J(bd.O)
        d,_=c2root(x,o,sign)
        y=x+[d]
        return eq(y,o)[:3]+[simple(y,o)]
    A=aux(C);D=aux(U)
    V=fmpq_mat([[v.mid().fmpq()for v in t.d]for t in A]).inv()
    assert V.det()!=0
    move=max(abs(sum(arb(V[i,j])*A[j].x for j in range(4))).upper()for i in range(4))
    con=max(sum(abs(arb(int(i==k))-sum(arb(V[i,j])*D[j].d[k]for j in range(4))).upper()
                for k in range(4))for i in range(4))
    ar=bd.ar
    assert move<ar("1e-139") and con<ar("1e-58") and move<arb(r)*(1-con)
    dp,dis=c2root(U,bd.O,sign)
    assert dis>ar("1e-22") and 0 not in dp
    E,H=eq(U+[dp],bd.O,True)
    assert all(0 in v for v in E[:5])
    assert all(0 not in v for v in E[5:])
    assert 0 in E[4]-simple(U+[dp],bd.O)
    good=H["guards"]+bd.original_front_guards(H)
    assert min(abs(v).lower()for v in good)>ar("8e-11")
    names=H["old"]+H["raw"][:2]+[bd.O]
    gap=min(abs(a-b).lower()for a,b in combinations(names,2))
    assert gap>ar(".0058")
    P8=early_p8(U+[dp],H,bd.O)
    assert ar(".2248")<P8<ar(".225")
    if emit:
        print("four independent equations at a real exact root; radius 1e-98, move < 1e-139, Lipschitz <1e-58")
        print("other paid constraint from exact quadratic; discriminant",dis.str(18),
              "; causal/physical guards >8e-11, separation >.0058")
        print("actual p8(chain7) nonzero",P8.str(18),"; three remaining gates",*[v.str(19)for v in E[5:]])
    return U+[dp],H

if __name__=="__main__":read(True)
