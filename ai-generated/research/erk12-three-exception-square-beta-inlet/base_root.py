"""Existence of an honest weighted five-site base by a small four-equation real contraction."""
from new_base import base,v,A0
from flint import arb,arb_mat,fmpq
Z,O=arb(0),arb(1)
N=4
class Jet:
    __slots__=('x','d')
    def __init__(self,x,d=None):self.x=arb(x);self.d=d if d is not None else [Z]*N
    @staticmethod
    def co(a):return a if isinstance(a,Jet) else Jet(a)
    def __add__(a,b):
        b=a.co(b);return Jet(a.x+b.x,[c+d for c,d in zip(a.d,b.d)])
    __radd__=__add__
    def __neg__(a):return Jet(-a.x,[-i for i in a.d])
    def __sub__(a,b):return a+-a.co(b)
    def __rsub__(a,b):return a.co(b)+-a
    def __mul__(a,b):
        b=a.co(b);return Jet(a.x*b.x,[c*b.x+d*a.x for c,d in zip(a.d,b.d)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=a.co(b);assert 0 not in b.x
        q=a.x/b.x;return Jet(q,[(c-q*d)/b.x for c,d in zip(a.d,b.d)])
    def __rtruediv__(a,b):return a.co(b)/a
    def __pow__(a,k):return Jet(a.x**k,[k*a.x**(k-1)*c for c in a.d])if k else Jet(1)
    def sqrt(a):
        assert a.x>0
        q=a.x.sqrt();return Jet(q,[c/(2*q)for c in a.d])
def center_from_seed():
    from certify import T,I
    r,w,u=(v.emb(I(T['center'][j]))for j in (0,4,3))
    return [r,w,u,A0[9][8]]
def run(emit=True):
    p=[arb(z.str(140, radius=False))for z in center_from_seed()]
    R=arb('1e-80')
    diag=[[arb(i==j) for j in range(N)]for i in range(N)]
    def eval(xs):
        f,_=base([Jet(z,d)for z,d in zip(xs,diag)],lambda a,b=1:Jet(fmpq(a,b)))
        return f
    ee=eval(p);J0=arb_mat([t.d for t in ee]).inv()
    M=arb_mat([[J0[i,j].mid()for j in range(N)]for i in range(N)])
    assert 0 not in M.det()
    E=M*arb_mat([[t.x]for t in ee])
    qq=[arb(a,R)for a in p]
    Q=arb_mat(diag)-M*arb_mat([t.d for t in eval(qq)])
    er=max(abs(E[i,0]).upper()for i in range(N))
    qr=max(sum(abs(Q[i,j]).upper()for j in range(N))for i in range(N))
    assert er<arb('1e-110') and qr<arb('1e-60') and er+qr*R<R
    _,ans=base(qq,v.rational)
    A,B,c,G,r,h,nu,I,F,DL,DP,L0,P0=ans
    from new_base import vcat
    for n,t in vcat[:85]:
        q=sum((a*b for a,b in zip(F(t),B)),Z)-I(n-1)
        assert 0 in q and q.rad()<arb('1e-55')
    if emit:
        print('weighted five-active base: contraction displacement',er.str(12),', derivative norm',qr.str(12))
        print('actual 85 normalized rooted square-density payouts at ten physical stages; clocks',*[p.str(12)for p in c])
    return qq,ans
if __name__=='__main__':run()
