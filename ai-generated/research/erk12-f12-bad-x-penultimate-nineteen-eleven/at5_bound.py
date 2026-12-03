"""A fixed explicit outward box for three uneliminated actual order-eleven equations."""
from flint import arb,arb_mat,fmpq,ctx
from math import prod
from itertools import combinations
from pathlib import Path
import json
import prerequisite
from bad_at5 import guarded_system as system
from bad_ingress import construct,poly,lo,hi

A=arb
N=3
def nz(x):
    assert 0 not in (x.x if isinstance(x,Jet) else x),x
    return x
def zr(x):
    assert 0 in x and x.rad()<A("1e-64"),x

class Jet:
    __slots__=("x","d")
    def __init__(self,x,d=None):self.x=A(x);self.d=list(d) if d is not None else [A(0)]*N
    @staticmethod
    def v(x):return x if isinstance(x,Jet) else Jet(x)
    def __add__(self,y):
        y=self.v(y);return Jet(self.x+y.x,[a+b for a,b in zip(self.d,y.d,strict=True)])
    __radd__=__add__
    def __neg__(self):return Jet(-self.x,[-a for a in self.d])
    def __sub__(self,y):return self+-self.v(y)
    def __rsub__(self,y):return self.v(y)+-self
    def __mul__(self,y):
        y=self.v(y);return Jet(self.x*y.x,[a*y.x+b*self.x for a,b in zip(self.d,y.d,strict=True)])
    __rmul__=__mul__
    def __truediv__(self,y):
        y=nz(self.v(y));q=self.x/y.x
        return Jet(q,[(a-q*b)/y.x for a,b in zip(self.d,y.d,strict=True)])
    def __rtruediv__(self,y):return self.v(y)/self
    def __pow__(self,k):
        assert k>=0
        if not k:return Jet(1)
        return Jet(self.x**k,[k*self.x**(k-1)*a for a in self.d])

def old_source():
    # Independently enclose the unique real physical old cubic root.
    lo0,hi0=lo,hi
    for _ in range(830):
        mi=(lo0+hi0)/2
        if poly.eval(mi)>0:hi0=mi
        else:lo0=mi
    toarb=lambda p: A(fmpq(str(p)))
    assert poly.eval(lo0)<0<poly.eval(hi0)
    box=A(toarb((lo0+hi0)/2),toarb((hi0-lo0)/2))
    assert box.rad()<A("1e-248")
    def cv(a):
        y=A(0)
        for q in a.to_list():y=y*box+toarb(q)
        return y
    A0,D,qf,ids,old,r,mark=construct()
    star=[A(0)]+[cv(v)for v in r["B4"]]
    return (list(map(cv,old)),[list(map(cv,p))for p in r["L"]],
            dict(k=cv(r["k"]),l=cv(r["l"]),star=star),
            ([list(map(cv,p))for p in A0],[list(map(cv,p))for p in D],
             [list(map(cv,p))for p in qf],ids))

def solve(emit=False):
    ctx.prec=1140
    old,L,P,F=old_source()
    spec=json.loads(Path(__file__).with_name("at5_center.json").read_text())
    fixed=[A(q)for q in spec["root"]]; ii=spec["ids"]; X=[fixed[i]for i in ii]
    R=A("1e-95"); Y=[A(x,R)for x in X]
    Id=[[A(i==j)for j in range(N)]for i in range(N)]
    def lift(cs,ctor):
        f=[ctor(v)for v in fixed]
        for i,q in zip(ii,cs,strict=True):f[i]=q
        return f
    def fg(cs):
        ct=lambda p:list(map(Jet,p))
        full=lift([Jet(q,v)for q,v in zip(cs,Id,strict=True)],Jet)
        C=dict(star=ct(P["star"]),k=Jet(P["k"]),l=Jet(P["l"]))
        return system(Jet(1),Jet(0),ct(old),[ct(p)for p in L],C,full,nz)[0]
    j0=arb_mat([v.d for v in fg(X)]).inv()
    M=arb_mat([[j0[i,j].mid()for j in range(N)]for i in range(N)])
    nz(M.det())
    F0=M*arb_mat([[v.x]for v in fg(X)])
    Q=arb_mat(Id)-M*arb_mat([v.d for v in fg(Y)])
    e=max(abs(F0[i,0]).upper()for i in range(N))
    q=max(sum(abs(Q[i,j]).upper()for j in range(N))for i in range(N))
    assert e<A("1e-110") and q<A("1e-65") and e+q*R<R
    g,S=system(A(1),A(0),old,L,P,lift(Y,A),nz)
    for v in g:zr(v)
    gap=min(abs(a-b).lower()for a,b in combinations(S["scalar"],2))
    assert gap>A(".0050")
    assert abs(S["cap"]).lower()>A(".15")
    assert abs(S["eTop"]).lower()>A("84")
    assert min(abs(v).lower()for v in S["e"][:6])>A(".0044")
    assert min(abs(v).lower()for v in S["masses"])>A(".00029")
    assert S["guard_a"]==A(".25") and abs(S["guard_b"]).lower()>A(".77")
    assert min(abs(v).lower()for v in S["guards"])>A("1e-12")
    assert max(abs(v).upper()for row in S["M"] for v in row)<A(3)
    assert S["c"][5] is old[3] and abs(S["t"][5]).lower()>A(".9")
    if emit:
        print("uneliminated three original equations, radius 1e-95; displacement",e.str(10),"contraction",q.str(10))
        print("actual disjoint scalar spacing",gap.str(12),"penultimate contact slope",S["cap"].str(12))
        print("dimension-three rationally anchored solve; all original masses, active rows and late column pivots guarded")
    return S,old,L,F,P

if __name__=="__main__":solve(True)
