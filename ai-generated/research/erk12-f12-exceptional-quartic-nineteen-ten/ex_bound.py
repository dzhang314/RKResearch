"""Exact outward interval contraction for the ten literal moved-old ingress equations."""
from pathlib import Path
import json
from flint import arb_mat
import prerequisite
from bound import *
from ex_system import system
N=9
class Jet:
    __slots__=("x","d")
    def __init__(self,x,d=None):
        self.x=arb(x);self.d=list(d)if d is not None else [arb(0)]*N
    @staticmethod
    def co(x):return x if isinstance(x,Jet)else Jet(x)
    def __add__(self,y):
        y=self.co(y);return Jet(self.x+y.x,[a+b for a,b in zip(self.d,y.d,strict=True)])
    __radd__=__add__
    def __neg__(self):return Jet(-self.x,[-a for a in self.d])
    def __sub__(self,y):return self+-self.co(y)
    def __rsub__(self,y):return self.co(y)+-self
    def __mul__(self,y):
        y=self.co(y)
        return Jet(self.x*y.x,[a*y.x+b*self.x for a,b in zip(self.d,y.d,strict=True)])
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.co(y);nz(y.x);r=self.x/y.x
        return Jet(r,[(a-r*b)/y.x for a,b in zip(self.d,y.d,strict=True)])
    def __rtruediv__(self,y):return self.co(y)/self
    def __pow__(self,k):
        assert k>=0
        if not k:return Jet(1)
        return Jet(self.x**k,[k*self.x**(k-1)*a for a in self.d])
def moved(emit=False):
    ga=[rat_root(J5,*br)if br is not None else O/2 for br in CLOCK_BR]
    cn=[ga[i]for i in PERM]
    gw=init(cn)["gauss"]
    X=[A(v)for v in json.loads(Path(__file__).with_name("ex_center.json").read_text())]
    Y=[arb(x,A("1e-155"))for x in X]
    E=[[arb(i==j)for j in range(N)]for i in range(N)]
    def f(points):
        return system(list(map(Jet,cn)),list(map(Jet,gw)),[Jet(A(c))for c in J5],
                      [Jet(x,e)for x,e in zip(points,E,strict=True)])[0]
    y0=f(X);J0=arb_mat([a.d for a in y0]).inv()
    M=arb_mat([[J0[i,j].mid()for j in range(N)]for i in range(N)]); nz(M.det())
    e=M*arb_mat([[v.x]for v in y0])
    w=max(abs(e[i,0]).upper()for i in range(N))
    B=arb_mat(E)-M*arb_mat([g.d for g in f(Y)])
    q=max(sum(abs(B[i,j]).upper()for j in range(N))for i in range(N))
    assert w<A("1e-190") and q<A("1e-129")
    g,P=system(cn,gw,list(map(A,J5)),Y)
    for v in g:zr(v)
    nz(P["det"]);nz(det3(P["pmat"]));nz(P["pivot"]);nz(P["C"]);zr(det2(P["e0"],P["ex"]))
    for u in [val(P["Q4"],c)for c in cn]:nz(u)
    for u,v in zip(P["K6"],[Z]+add(list(map(A,J5)),P["B4"]),strict=True):zr(u-v)
    assert any(0 not in v for v in P["B4"])
    if emit:
        print("nine uneliminated original equations; radius 1e-155 inverse displacement",w.str(8),"derivative bound",q.str(8))
        print("true moved old sites",*[v.str(17)for v in P["xy"][:5]],"theta",P["xy"][5].str(19))
        print("true source-to-x/y-response pivot",P["det"].str(20))
    return P
if __name__=="__main__":moved(True)
