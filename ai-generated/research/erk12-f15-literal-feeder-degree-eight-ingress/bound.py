"""Outward rigorous joint nine-dimensional contraction; not an optimizer."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from scalar import eq,val,add,scale

ctx.prec=1500
N=5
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
    def sqrt(self):
        assert self.x>0
        q=self.x.sqrt()
        return J(q,(v/(2*q)for v in self.d))
def lift(c):
    return [J(x,(arb(int(i==j))for j in range(N)))for i,x in enumerate(c)]

def read(emit=False):
    import json
    c=list(map(rat,json.loads(Path(__file__).with_name("root.json").read_bytes())))
    radius=rat("1e-140")
    C=[arb(p)for p in c]
    R=[arb(p,radius)for p in c]
    A=eq(lift(C),J(O));D=eq(lift(R),J(O))
    M=fmpq_mat([[u.mid().fmpq()for u in q.d]for q in A])
    Q=M.inv();assert Q.det()!=0
    move=max(abs(sum(arb(Q[i,j])*A[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(arb(int(i==k))-sum(arb(Q[i,j])*D[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<ar("1e-220") and con<ar("1e-101") and move<arb(radius)*(1-con)
    F,U=eq(R,O,True)
    assert all(0 in x for x in F+U["truth"])
    clocks=[Z]+U["rr"]+[U[k]for k in ("h","e","z","w","a")]+[O]
    gap=min(abs(a-b).lower()for a,b in combinations(clocks,2))
    assert gap>ar(".022")
    assert min(abs(d).lower()for d in U["guards"])>ar("3.8e-10")
    assert all(0<v<1 for v in clocks[1:-1])
    assert abs(U["first_next"]).lower()>ar("6.17e-7")
    if emit:
        print("five actual degree-eight ingress equations; radius 1e-140, move < 1e-220, contraction < 1e-101")
        print("rho,u/rho,x/rho,y/rho,a",*[v.str(19)for v in R])
        print("old h,e,z,w",*[U[k].str(18)for k in ("h","e","z","w")])
        print("actual visible amplitude and degree-seven coefficient",U["om"].str(19),U["lead7"].str(18))
        print("actual scalar offsets in degrees 12 and 13",U["eps12"].str(18),U["eps13"].str(18))
        print("next independent high moment recurrence (unpaid)",U["first_next"].str(22))
    return R,U
if __name__=="__main__":read(True)
