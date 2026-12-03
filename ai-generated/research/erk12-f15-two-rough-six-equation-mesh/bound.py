"""Outward rigorous joint nine-dimensional contraction; not an optimizer."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from scalar import eq,val,nodal,I,add,scale

ctx.prec=1500
N=6
Z,O=arb(0),arb(1)
def rat(s):
    r=F(s)
    return fmpq(r.numerator,r.denominator)
def ar(s):return arb(rat(s))
class J:
    def __init__(self,x,d=None):
        self.x=arb(x)
        self.d=tuple(d)if d is not None else (Z,)*N
    @staticmethod
    def get(t):return t if isinstance(t,J)else J(t)
    def __add__(self,t):
        t=self.get(t)
        return J(self.x+t.x,(a+b for a,b in zip(self.d,t.d,strict=True)))
    __radd__=__add__
    def __neg__(self):return J(-self.x,(-v for v in self.d))
    def __sub__(self,t):return self+-self.get(t)
    def __rsub__(self,t):return self.get(t)+-self
    def __mul__(self,t):
        t=self.get(t)
        return J(self.x*t.x,(self.x*b+t.x*a for a,b in zip(self.d,t.d,strict=True)))
    __rmul__=__mul__
    def __truediv__(self,t):
        t=self.get(t)
        assert 0 not in t.x
        q=self.x/t.x
        return J(q,((a-q*b)/t.x for a,b in zip(self.d,t.d,strict=True)))
    def __rtruediv__(self,t):return self.get(t)/self
    def __pow__(self,k):
        if not k:return J(O)
        assert k>0 and isinstance(k,int)
        return J(self.x**k,(k*self.x**(k-1)*v for v in self.d))
def lift(c):
    return [J(x,(arb(int(i==j))for j in range(N)))for i,x in enumerate(c)]

def iso(poly,a,b,n=290):
    lo,hi=F(a),F(b)
    def s(q):
        v=val(poly,ar(q))
        return 1 if v>0 else -1 if v<0 else 0
    sl,sr=s(lo),s(hi)
    assert sl*sr==-1
    for i in range(n):
        m=(lo+hi)/2
        d=s(m)
        assert d!=0
        if d==sl:lo=m
        else:hi=m
    return arb(rat((lo+hi)/2),rat((hi-lo)/2))

def read(emit=False):
    import json
    c=list(map(rat,json.loads(Path(__file__).with_name("moving_root.json").read_bytes())))
    r=rat("1e-110")
    C=[arb(p)for p in c]
    V=[arb(p,r)for p in c]
    A=eq(lift(C),J(O))
    B=eq(lift(V),J(O))
    M=fmpq_mat([[u.mid().fmpq()for u in q.d]for q in A])
    Q=M.inv()
    assert Q.det()!=0
    move=max(abs(sum(arb(Q[i,j])*A[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(arb(int(i==k))-sum(arb(Q[i,j])*B[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<ar("1e-215") and con<ar("1e-88") and move<arb(r)*(1-con)
    H,R=eq(V,O,True)
    assert all(0 in a for a in H)
    rr=[iso(R["LL"],lo,hi)for lo,hi in [(".092",".093"),(".410",".411"),(".591",".592"),(".815",".817")]]
    nodes=[Z]+rr+[R[k]for k in ("h","e","z","w","a","b")]+[O]
    gap=min(abs(a-b).lower()for a,b in combinations(nodes,2))
    assert gap>ar(".034")
    assert min(abs(u).lower()for u in R["guards"])>ar("8.7e-9")
    assert abs(R["hightap"])>ar(19)
    assert min(nodes[1:])>0 and all(v<1 for v in nodes[1:-1])
    def polyp(a):
        return sum((i+1)*v*a**i for i,v in enumerate(R["Q"][1:]))
    assert all(0 not in polyp(R[x])for x in ("z","w"))
    R["roots"]=rr
    if emit:
        print("six exact scalar equations; certified radius 1e-110, move < 1e-215, contraction < 1e-88")
        print("physical h,e,cubic,beta,z,w",*[v.str(20)for v in V])
        print("offsites a,b",R["a"].str(20),R["b"].str(20),"live signed high e-tap",R["hightap"].str(17))
        print("clock separation > .034; all scalar guards > 8.7e-9; four distinct real rough roots")
    return V,R
if __name__=="__main__":read(True)
