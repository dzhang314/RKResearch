"""Outward rigorous joint nine-dimensional contraction; not an optimizer."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from formula import gates,det,val,I,mul,nodal

ctx.prec=860
N=9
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
    c=list(map(rat,json.loads(Path(__file__).with_name("root.json").read_bytes())))
    radius=rat("1e-58")
    C=[arb(t)for t in c];V=[arb(t,radius)for t in c]
    Cj=gates(*lift(C)); Vj=gates(*lift(V))
    Q=fmpq_mat([[v.mid().fmpq()for v in t.d]for t in Cj]).inv()
    assert Q.det()!=0
    move=max(abs(sum(arb(Q[i,j])*Cj[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(int(i==k)-sum(arb(Q[i,j])*Vj[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<arb(radius)/4 and con<ar("1/4")
    g,R=gates(*V,extra=True)
    assert all(0 in u for u in g)
    E,d,t,z,a=V[:5]
    guards=[t,t-2,R["v"],R["v"]-2,R["W"],R["dd"],R["pivot"],R["Ex"][0],
            det(R["Ex"],R["Ey"]),R["tap"],val(R["Q"],d),R["htaps"][0],R["htaps"][1],
            val([(i+1)*v for i,v in enumerate(R["Q"][1:])],a)]
    guards += [arb(v)-arb(w)for v,w in combinations(R["old"]+[a,O],2)]
    nz=posguard(guards)
    assert nz>ar("1e-20") and move<ar("1e-150") and con<ar("1e-36")
    if emit:
        print("nine original real equations, exact rational preconditioner, radius 1e-58")
        print("outward move < 1e-150, contraction < 1e-36, all individual guards > 1e-20")
        print("relative e, physical h, opening theta, relative z, actual a",*[t.str(24)for t in V[:5]])
        print("both actual h taps and original y tap",*[t.str(16)for t in R["htaps"]+[R["tap"]]])
    return V,R
if __name__=="__main__":read(True)
