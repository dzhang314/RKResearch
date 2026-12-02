"""Outward exact rank of the original physical and two projective equations."""
from hashlib import sha256
from pathlib import Path
from os import environ
import sys
src=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))/'erk12-f8-twelve-scalar-grade-six-contact'/'high.py'
assert sha256(src.read_bytes()).hexdigest()=='e276f1f94c58f2133ec217b1983e85f07451ea600a7e9fc99769dccac37aac97'
sys.path.insert(0,str(src.parent))
from high import *
import bound as B
from flint import arb_mat

def inputs():
    K=B.contract()
    s=__import__('json').loads((P/'centers.json').read_text())
    ps=list(map(B.aQ,s['fixed']))
    for j,k in zip(s['indices'],s['center'][4:]):
        ps[j]=B.box(B.aQ(k),B.aQ(s['radius']))
    return [K['Y'][-1],K['C'][-1],K['a'],K['t1'],*ps,*K['T'][8:]]

def calculate(x,which):
    Q=B.dQ;z=Q(0)
    F,K=equations(x[:4],x[4:12],Q,B.audit,B.guard)
    K['T']=[*K['T'],x[3],x[12],x[13]]
    F += [ev(K['W'],x[j],z)for j in (12,13)]
    c=cardinal(K['T'],Q)
    c=[q/c[0]for q in c]
    c=K['C']+c[7:]
    U,H,S,g=projective8(K,Q,c,which)
    h=[t/s for s,t in U]
    return F+[h[1]-h[0],h[2]-h[0]]

def main():
    x=inputs()
    B.DIM=14
    X=[B.AD(v,[B.one if i==j else B.zero for i in range(14)])for j,v in enumerate(x)]
    for which,indices,lo,hi in (
      (0,[0,1,2,3,4,5,7,9,11,12,13],'.402','.404'),
      (1,[0,1,2,3,4,5,7,8,11,12,13],'2395','2397')):
        f=calculate(X,which)
        for a in f[:9]:B.audit(a)
        J=[list(q.d)for q in f]
        t=arb_mat([[r[i]for i in indices]for r in J]).det()
        assert B.aQ(lo)<t<B.aQ(hi)
        assert all(0 not in a.value for a in f[-2:])
        print('tail order',which,'original 11×11 Jacobian det',t.str(22))
        print('actual high ratio differences',*[a.value.str(20)for a in f[-2:]])
if __name__=='__main__':main()
