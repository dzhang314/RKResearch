"""Outward rigorous joint four-dimensional contraction; not an optimizer."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from formula import formula,det,val,I,mul,nodal

ctx.prec=860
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
    assert q["pivot"]==0
    c=list(map(rat,q["center"]))
    radius=rat("1e-65")
    C=[arb(t)for t in c]
    V=[arb(t,radius)for t in c]
    Cj=formula(*lift(C),q["pivot"])
    Vj=formula(*lift(V),q["pivot"])
    Q=fmpq_mat([[v.mid().fmpq()for v in t.d]for t in Cj]).inv()
    assert Q.det()!=0
    move=max(abs(sum(arb(Q[i,j])*Cj[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(int(i==k)-sum(arb(Q[i,j])*Vj[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<arb(radius)/4 and con<ar("1/4")
    gates,g=formula(*V,q["pivot"],extra=True)
    assert all(0 in t for t in gates)
    s,z,x,e=V
    h=g["h"]
    K6=nodal(g["old"][:-1])
    guards=[g["L"][0],g["den"],g["dh"],g["tap"],g["tapmode"],g["pair"],
           g["sig_den"],s-g["sig_release"],val(g["P12"],h/z),
           val(K6,e),I(K6,h),det(g["ex"],g["ey"])]
    guards+=[arb(a)-arb(b)for a,b in combinations(g["old"]+[O],2)]
    lower=posguard(guards)
    assert ar(".2655")<e<ar(".2656")
    assert move<ar("1e-148") and con<ar("1e-47") and lower>ar("3e-7")
    if emit:
        print("four original equations (invisible x read, rank loss on x/y, Jacobi root)")
        print("exact rational preconditioner, radius 1e-65, move < 1e-148, contraction < 1e-47")
        print("all lower/primitive/separation guards > 3e-7")
        print("sigma rho x y h e",*[a.str(24)for a in [s,z,x,g["y"],h,e]])
    return V,g

if __name__=="__main__":read(True)
