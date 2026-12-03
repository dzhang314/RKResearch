"""Five original equations for the live order-eleven raw attachment."""
from pathlib import Path
from flint import arb_mat
import json
import anchor11
from ex_front import geom
from ex_bound import arb,nz,A,zr,O,Z
from p11 import raw_poly,columns,val
def data(F):
    return F["Q4"],F["L"][0],F["L"][2],F["K6"],F["J5"],F["eps"]
def system(X,Q,L,H,K,J,eps):
    o=X[0]*0+1; d=33*o/200
    r0,r1,r2,a,b=X; raw=[*X,d,o]
    _,res,vals,R6=raw_poly(a,b,d,Q,J)
    g,S=columns(raw,Q,L,H,K,eps)
    return [val(R6,c)for c in (r0,r1,r2)]+g,S,raw,R6,vals
N=5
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
def solve(emit=False):
    F=geom()
    x=[A(v)for v in json.loads(Path(__file__).with_name("p11_center.json").read_text())]
    E=[[arb(i==j)for j in range(N)]for i in range(N)]
    B=[arb(c,A("1e-110"))for c in x]
    Q,L,H,K,J,eps=data(F)
    P=[list(map(Jet,v))for v in (Q,L,H,K,J)]+[Jet(eps)]
    def f(coords):return system([Jet(v,e)for v,e in zip(coords,E,strict=True)],*P)[0]
    y0=f(x)
    N0=arb_mat([y.d for y in y0]).inv()
    M=arb_mat([[N0[i,j].mid()for j in range(N)]for i in range(N)])
    nz(M.det())
    r=M*arb_mat([[v.x]for v in y0])
    move=max(abs(r[i,0]).upper()for i in range(N))
    D=arb_mat(E)-M*arb_mat([v.d for v in f(B)])
    rate=max(sum(abs(D[i,j]).upper()for j in range(N))for i in range(N))
    assert move<A("1e-133") and rate<A("1e-91")
    eq,S,raw,R6,vals=system(B,*data(F))
    for v in eq:zr(v)
    for v in vals[2:]:nz(v)
    if emit:
        print("original five-equation real raw-root contraction radius 1e-110; center move",move.str(10),"derivative",rate.str(10))
        print("actual six chronological nonterminal roots",*[r.str(18)for r in raw[:6]])
        print("quadratic mesh and nonzero J5 coefficient",*[v.str(20)for v in vals])
    return F,S,raw,R6,vals
if __name__=="__main__":solve(True)
