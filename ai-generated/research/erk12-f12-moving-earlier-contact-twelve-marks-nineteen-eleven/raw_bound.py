"""Uniform interval Newton proof over the separately certified algebraic old bank."""
from flint import arb, arb_mat, ctx
from pathlib import Path
import json
from old_source import old_solve
from circuit import compute
class Jet:
  def __init__(self,v,dx=0,dy=0):
    self.v=arb(v);self.der=(arb(dx),arb(dy))
  @staticmethod
  def of(a):return a if isinstance(a,Jet) else Jet(a)
  @staticmethod
  def mk(v,dr):return Jet(v,*dr)
  def __add__(self,x):
    x=self.of(x);return self.mk(self.v+x.v,[a+b for a,b in zip(self.der,x.der,strict=True)])
  __radd__=__add__
  def __neg__(self):return self.mk(-self.v,[-d for d in self.der])
  def __sub__(self,x):return self+-self.of(x)
  def __rsub__(self,x):return self.of(x)+-self
  def __mul__(self,x):
    x=self.of(x);return self.mk(self.v*x.v,[a*x.v+b*self.v for a,b in zip(self.der,x.der,strict=True)])
  __rmul__=__mul__
  def __truediv__(self,x):
    x=self.of(x);nz(x);q=self.v/x.v;return self.mk(q,[(a-q*b)/x.v for a,b in zip(self.der,x.der,strict=True)])
  def __rtruediv__(self,x):return self.of(x)/self
  def __pow__(self,k):
    return self.mk(self.v**k,[(k*self.v**(k-1)*q if k else arb(0))for q in self.der])
def nz(x):
    assert 0 not in (x.v if isinstance(x,Jet)else x),x
    return x
def sqrt(x):
    if isinstance(x,Jet):
        w=x.v.sqrt();assert x.v>0;return Jet(w,*[v/(2*w)for v in x.der])
    assert x>0;return x.sqrt()
def nznear(x):assert 0 in x and x.rad()<arb('1e-25'),x
def solve(emit=False):
    _,data=old_solve();ctx.prec=900
    names=('old','V','DV','Lx','Ly','Lh','K6');prop={n:data[n]for n in names}
    dJ={n:[Jet(v)for v in vals]for n,vals in prop.items()}
    C=[arb(v)for v in json.loads(Path(__file__).with_name('raw-center.json').read_text())]
    R=arb('1e-56');Y=[arb(v,R)for v in C];I=arb_mat([[1,0],[0,1]])
    def g(inp):
      xx=[Jet(x,int(i==0),int(i==1))for i,x in enumerate(inp)]
      return compute(Jet(0),Jet(1),dJ,xx,sqrt,nz)[0]
    g0=g(C);j0=arb_mat([t.der for t in g0]).inv()
    m=arb_mat([[j0[i,j].mid()for j in (0,1)]for i in (0,1)]);nz(m.det())
    E=m*arb_mat([[q.v]for q in g0]);B=I-m*arb_mat([v.der for v in g(Y)])
    e=max(abs(E[i,0]).upper()for i in (0,1));l=max(sum(abs(B[i,j]).upper()for j in (0,1))for i in (0,1))
    assert e<arb('1e-65') and l<arb('1e-29') and e+l*R<R,(e,l)
    gr,H=compute(arb(0),arb(1),prop,Y,sqrt,nz)
    for q in gr:nznear(q)
    if emit:
        print("Two original chronological equations: uniform Banach box radius 1e-56, center displacement",e.str(8),"contraction",l.str(8))
    return H,prop
if __name__=='__main__':solve(True)
