"""Outward contraction for the five physical earlier-contact old gates."""
from flint import arb, arb_mat, ctx
from pathlib import Path
import json
from gate import gate

N=5
def nz(x):
    assert 0 not in (x.x if isinstance(x,Jet) else x),x
    return x
class Jet:
    __slots__=("x","d")
    def __init__(self,x,d=None):self.x=arb(x);self.d=list(d)if d is not None else [arb(0)]*N
    @staticmethod
    def co(x):return x if isinstance(x,Jet) else Jet(x)
    def __add__(self,y):
        y=self.co(y);return Jet(self.x+y.x,[a+b for a,b in zip(self.d,y.d,strict=True)])
    __radd__=__add__
    def __neg__(self):return Jet(-self.x,[-a for a in self.d])
    def __sub__(self,y):return self+-self.co(y)
    def __rsub__(self,y):return self.co(y)+-self
    def __mul__(self,y):
        y=self.co(y);return Jet(self.x*y.x,[a*y.x+b*self.x for a,b in zip(self.d,y.d,strict=True)])
    __rmul__=__mul__
    def __truediv__(self,y):
        y=nz(self.co(y));q=self.x/y.x
        return Jet(q,[(a-q*b)/y.x for a,b in zip(self.d,y.d,strict=True)])
    def __rtruediv__(self,y):return self.co(y)/self
    def __pow__(self,k):
        assert k>=0
        if not k:return Jet(1)
        return Jet(self.x**k,[k*self.x**(k-1)*a for a in self.d])

def check0(x):
    assert 0 in x and x.rad()<arb("1e-72"),x

def solve(emit=False):
    ctx.prec=900
    R=arb("1e-100")
    X=[arb(x)for x in json.loads(Path(__file__).with_name("center.json").read_text())]
    Y=[arb(t,R)for t in X]
    Id=[[arb(i==j)for j in range(N)]for i in range(N)]
    def ff(P):return gate(Jet(0),Jet(1),[Jet(x,d)for x,d in zip(P,Id,strict=True)],nz)[0]
    j0=arb_mat([v.d for v in ff(X)]).inv()
    M=arb_mat([[j0[i,j].mid()for j in range(N)]for i in range(N)])
    nz(M.det())
    E=M*arb_mat([[v.x]for v in ff(X)])
    Q=arb_mat(Id)-M*arb_mat([v.d for v in ff(Y)])
    e=max(abs(E[i,0]).upper()for i in range(N))
    l=max(sum(abs(Q[i,j]).upper()for j in range(N))for i in range(N))
    assert e<arb("1e-130") and l<arb("1e-70") and e+l*R<R
    g,S=gate(arb(0),arb(1),Y,nz)
    for u in g:check0(u)
    for name in ["tap","hx","hy","k","l","det","rH"]:nz(S[name])
    assert S["I"](S["K5"],Y[3]) and 0 not in S["I"](S["K5"],Y[3])
    old=S["old"]
    gap=min(abs(x-y).lower()for i,x in enumerate(old)for y in old[i+1:])
    assert gap>arb(".025")
    for p in (S["B4"],S["Lx"],S["Ly"]):
        for v in [S["V"],S["DV"],S["add"](S["V"],[arb(0)]+S["scale"](S["V"],-arb(1)))]:
            check0(S["ip"](p,v))
    assert all(nz(S["v"](S[k],old[3]))for k in ("Lx","Ly","Lh"))
    assert arb("1.15")<S["k"]<arb("1.16") and arb("-.31")<S["l"]<arb("-.30")
    assert 0 not in (S["Theta"]*S["f"]-2) and 0 not in (S["Theta"]-2)
    assert abs(S["rH"])>arb("1e-5") and abs(S["tap"])>arb(".024") and abs(S["hx"])>arb(".05") and abs(S["hy"])>arb(".20")
    if emit:
        print("Theta=17/5, five true unscaled high equations; both literal donors",S["k"].str(12),S["l"].str(12))
        print("original 5-equation Banach box radius 1e-100, movement",e.str(10),"contraction",l.str(10))
        print("literal old spacing",gap.str(12),"r_h(V)",S["rH"].str(12),"two original h taps",S["hx"].str(13),S["hy"].str(13))
        print("disjoint earlier bad x and nontruthful late h; genuine lower/H/source/contact denominator gates")
    return Y,S

if __name__=="__main__":solve(True)
