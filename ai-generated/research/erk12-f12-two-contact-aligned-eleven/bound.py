"""Outward rigorous joint six-dimensional contraction; not an optimizer."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from eq import calculate,val,det

ctx.prec=1000
N=4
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
def posguard(row):
    assert all(0 not in v for v in row)
    return min(abs(v).lower() for v in row)

def read(emit=False):
    import json
    q=json.loads(Path(__file__).with_name("root.json").read_bytes())
    c=list(map(rat,q["center"]))
    radius=rat("1e-55")
    C=[arb(t)for t in c]
    V=[arb(t,radius)for t in c]
    Cj=calculate(*lift(C))
    Vj=calculate(*lift(V))
    Q=fmpq_mat([[v.mid().fmpq()for v in t.d]for t in Cj]).inv()
    assert Q.det()!=0
    move=max(abs(sum(arb(Q[i,j])*Cj[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(int(i==k)-sum(arb(Q[i,j])*Vj[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<arb(radius)/4 and con<ar("1/4")
    g,b=calculate(*V,full=True)
    assert all(0 in u for u in g)
    assert ar(".6285")<V[0]<ar(".6286")
    guard=[b[k]for k in ("D0","D1","D2","P3v","denH","Dn","etaP","det7","third_y","va","vb")]
    guard+=b["masses"][6:]
    guard += [r-t for r,t in combinations(b["old"]+b["off"],2)]
    lo=posguard(guard)
    assert move<ar("1e-99") and con<ar("1e-28") and lo>ar("1e-7")
    if emit:
        print("four original real equations, exact rational preconditioner, radius 1e-55")
        print("outward displacement < 1e-99, contraction < 1e-28, explicit guarded denominators > 1e-7")
        print("x y and first two raw clocks",*[a.str(23)for a in V])
        print("fifth offsite clock, actual source and two late pivots",b["off"][-1].str(19),*[b[k].str(11)for k in ("det7","D1","D0")])
    return V,b

if __name__=="__main__":read(True)
