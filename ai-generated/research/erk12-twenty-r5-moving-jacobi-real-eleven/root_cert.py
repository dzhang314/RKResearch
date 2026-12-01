"""Exact ten-dimensional contraction for the original three gates plus seven roots."""
from pathlib import Path
from fractions import Fraction as F
import json,sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-r5-moving-jacobi-depth-four'))
from verify import I,ev,Qcoef,masses,data,deriv,det3
N=10
DEN=2**320
def rd(v):
    v=I.co(v)
    l,u=v.l*DEN,v.u*DEN
    return I(F(l.numerator//l.denominator,DEN),F(-((-u.numerator)//u.denominator),DEN))
class D:
    __slots__=('v','p')
    def __init__(self,v,p=None):
        self.v=rd(v)
        self.p=tuple(rd(x)for x in ([0]*N if p is None else p))
    @staticmethod
    def co(v):return v if isinstance(v,D) else D(v)
    def __add__(x,y):
        y=D.co(y);return D(x.v+y.v,[a+b for a,b in zip(x.p,y.p,strict=True)])
    __radd__=__add__
    def __neg__(x):return D(-x.v,[-a for a in x.p])
    def __sub__(x,y):return x+-D.co(y)
    def __rsub__(x,y):return D.co(y)+-x
    def __mul__(x,y):
        y=D.co(y);return D(x.v*y.v,[a*y.v+x.v*b for a,b in zip(x.p,y.p,strict=True)])
    __rmul__=__mul__
    def __truediv__(x,y):
        y=D.co(y);u=x.v/y.v
        return D(u,[(a-u*b)/y.v for a,b in zip(x.p,y.p,strict=True)])
    def __rtruediv__(x,y):return D.co(y)/x
    def __pow__(x,n):
        assert n>=0
        y=D(1)
        for k in range(n):y=y*x
        return y
def diag(i,n):
    return [F(k==i)for k in range(n)]
def inv(A):
    M=[list(row)+diag(i,len(A))for i,row in enumerate(A)];n=len(A)
    for j in range(n):
        k=max(range(j,n),key=lambda i:abs(M[i][j]))
        assert M[k][j]
        M[j],M[k]=M[k],M[j];v=M[j][j]
        M[j]=[t/v for t in M[j]]
        for i in range(n):
            if i==j:continue
            v=M[i][j];M[i]=[x-v*y for x,y in zip(M[i],M[j],strict=True)]
    return [row[n:]for row in M]
def mid(t):return (t.l+t.u)/2
def maxabs(t):return max(abs(t.l),abs(t.u))
def evaluate(X,order,rho,r):
    v=[D(q,diag(i,N))for i,q in enumerate(X)]
    Q=Qcoef(*v[:3]);ys=[D(0)]+v[3:]
    w=masses(ys)
    s=data(ys,w,Q,order,rho,r)
    f=[ev(Q,y)for y in ys[1:]]+s['gate']
    assert len(f)==N
    return [t.v for t in f],[t.p for t in f]
def certificate():
    C=json.loads(Path(__file__).with_name('center.json').read_text())
    center=list(map(F,C['params']+C['nodes']))
    order=tuple(C['order']);rho=C['rho'];r=C['r']
    radii=F(1,10**34)
    B=[I(t-radii,t+radii)for t in center]
    Fc,Jc=evaluate([I(x)for x in center],order,rho,r)
    _,J=evaluate(B,order,rho,r)
    L=inv([[mid(t)for t in row]for row in Jc])
    R=2**170
    V=[[F(round(z*R),R)for z in row]for row in L]
    E=[[F(i==j)-sum(V[i][k]*J[k][j]for k in range(N))for j in range(N)]for i in range(N)]
    shift=[sum(v*q for v,q in zip(row,Fc,strict=True))for row in V]
    smax=max(sum(maxabs(t)for t in rr)for rr in E)
    cmax=max(map(maxabs,shift))
    assert smax<F(1,10**12) and cmax<F(1,10**55)
    assert cmax+smax*radii<radii
    Q=Qcoef(*B[:3]);ys=[I(0)]+B[3:]
    assert ys[1].l>0 and ys[-1].u<1 and all(a.u<b.l for a,b in zip(ys,ys[1:]))
    assert all(ev(deriv(Q),y).sign()for y in ys[1:])
    w=masses(ys)
    assert all(q.l>F(1,100)for q in w)
    p=data(ys,w,Q,order,rho,r)
    DD=p['D']; cond=DD[0][0]*DD[1][1]-DD[0][1]*DD[1][0]
    assert all(t.sign()for t in (p['S'][0],p['k'],DD[0][0],cond,det3(DD[:3])))
    print('exact contraction radius 10^-34 in all ten original variables')
    print('fixed point derivative norm upper < 10^-12; center displacement < 10^-55')
    print('ALL raw equations: seven Q(y_i) and three original compatibility minors')
    print('all eight weights > 1/100; true donor minors',DD[0][0],cond,det3(DD[:3]))
    print('PASS: unique guarded real three-gate mesh, not yet ordinary order twelve')
    return Q,ys,w,p,order,rho,r
if __name__=='__main__':certificate()
