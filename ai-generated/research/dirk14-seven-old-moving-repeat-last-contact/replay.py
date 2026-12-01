"""Exact outward rank + physical last-contact join, then an independent paid-budget test."""
from fractions import Fraction
from itertools import combinations,permutations
from pathlib import Path
import sys
from flint import arb,fmpq,ctx
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dirk14-seven-old-moving-repeat-rank"))
from gates import exact_chart,evaluate,D,I,prod,hull,live,solve
ctx.prec=384
def q(s,d=None):
    if d is not None:return fmpq(s,d)
    if isinstance(s,str):
        a=Fraction(s)
        return fmpq(a.numerator,a.denominator)
    return fmpq(s)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def det(A):
    ret=0
    for p in permutations(range(len(A))):
        a=(-1)**sum(p[i]>p[j] for i in range(len(A)) for j in range(i+1,len(A)))
        for i,j in enumerate(p):a*=A[i][j]
        ret+=a
    return ret

class Jet:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        self.v=arb(v)
        self.g=(arb(0),)*4 if g is None else tuple(map(arb,g))
    def __neg__(self):return Jet(-self.v,[-x for x in self.g])
    def __add__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v+w.v,[a+b for a,b in zip(self.g,w.g)])
    __radd__=__add__
    def __sub__(self,w):return self+(-w)
    def __rsub__(self,w):return -self+w
    def __mul__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v*w.v,[a*w.v+self.v*b for a,b in zip(self.g,w.g)])
    __rmul__=__mul__
    def __truediv__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        assert live(w)
        h=self.v/w.v
        return Jet(h,[(a-h*b)/w.v for a,b in zip(self.g,w.g)])
    def __rtruediv__(self,w):return Jet(w)/self
    def __pow__(self,k):
        assert k>=0
        s=Jet(1)
        for _ in range(k):s*=self
        return s

CR=list(map(q,[
    "-0.587170580466364041838976340862788656396596244111633",
    "0.150967108861853872843301516324505615473622397545119",
    "0.483001958337628827894955201433352841317420736140648",
    "0.444207272327790014954175072464437048473967336549106",
]))
M0=[
    "-0.003403457810144096698342155970815711042939 -0.006287832322457901231357243169056485486272 -0.103208277412526842673340439626782662503699 -0.000029128513559141034286928846376801111789",
    "-0.027385406751041754054305224491150840045899 -0.085001645721689865531493789529713694161976 -0.195101560035257987629813973822598097038129 -0.000055063591597225978612921295453306160440",
    "-0.012029351154862216095112581309342765365321 0.117734512924140296768360924796031525151940 -1.885580382863000098465838051602949652503416 -0.000532168108276253963755999762553715619025",
    "0.043209781817714776733667089040490340350148 -0.110961214055302960380274994545003857803285 0.732392191208051181759693052485666352130956 0.000996198916373001335107492545228894000675",
]
M0=[list(map(q,row.split()))for row in M0]
V0=q(39,100)
RAD=q(1,10**32)
QISO=list(map(q,[
    "-0.870327279658503855310101268036995419",
    "-0.201605767642700465954647733161004003",
    "0.444207272327790014954175072464437048",
    "0.865297611620030050075287721808254736",
]))
def box(a,e):return arb(a)+arb(0,e)

def F(a,v):
    r,s,t,b=a
    ff,data=exact_chart((r,s,t,v))
    P,H,kap,L,W,u,R,g,*_=data
    y,z=(1+r)/2,(1+b)/2
    Hy=(R+r)/evaluate(W,r)+g
    Hz=(R+b)/evaluate(W,b)
    E=Hy*z*z*(3*y-z)-Hz*y*y*(3*z-y)
    return [*ff,evaluate(P,b),E],data

def contract():
    assert det(M0)
    X=[box(x,RAD)for x in CR]
    f0,_=F(list(map(arb,CR)),arb(V0))
    ff,_=F([Jet(x,[int(i==j)for j in range(4)])for i,x in enumerate(X)],Jet(V0))
    M=[list(map(arb,row))for row in M0]
    for i in range(4):
        assert abs(dot(M[i],f0))<arb(RAD/2)
        assert sum(abs((i==j)-dot(M[i],[f.g[j]for f in ff]))for j in range(4))<arb(q(1,4))
    print("Four-way simultaneous real contraction pays both moving rank rows, the true third quartic root and the last-two ratio.",flush=True)
    return X

def original_taps(X):
    r,s,t,b=X
    v=arb(V0)
    ff,data=F(X,v)
    P,H,kap,L,W,u,R,g,C,S,A0,mu,pv=data
    eps=q(1,10**24)
    nodes=[]
    for c in QISO:
        assert evaluate(P,arb(c-eps))*evaluate(P,arb(c+eps))<0
        nodes.append(box(c,eps))
    assert nodes[2].contains(b)
    labels=[arb(-1),arb(1),r,s,t,v,u,*nodes,arb(q(1,5)),arb(q(3,5)),
            arb(q(3,5)).sqrt(),-arb(q(3,5)).sqrt()]
    assert all(abs(a-c)>arb(q(1,100))for a,c in combinations(labels,2))
    assert all(-1<a<1 for a in [r,s,t,v,u,*nodes])
    assert all(live(evaluate(kap,a))and live(evaluate(D(H),a))
               for a in [arb(-1),arb(1),r,s,t,v,*nodes])
    assert live(evaluate(H,u))
    assert live(I(prod([-arb(1),arb(0),arb(1)],hull(arb(q(1,5)),arb(q(3,5)),u))))
    # In particular actual chronology can end with (p3,r+);
    # last/penu are distinct and the r+ split contributes to the true h_y.
    y,z,x=(1+r)/2,(1+b)/2,(1+u)/2
    assert all(live(a)for a in (g,y,z,x,x-y,x-z,y-z,3*y-z,3*z-y,
                               (R+r)/evaluate(W,r)+g,(R+b)/evaluate(W,b)))
    assert all(live(a)for a in (A0,mu,pv,det([*C[:3],S])))
    raw,pad=[R,arb(1),arb(0),g],[arb(0),R,arb(1),r*g]
    sb=dot(S,raw);assert live(sb)
    a=-dot(C[2],raw)/sb
    # q_b has zero r- output and the s tap is forced by the true unpadded g read.
    discrepancy=dot(C[2],pad)+a*dot(S,pad)
    assert arb(25)<discrepancy<arb(27)
    print("All clock, physical last-contact, exact scalar weight and true independent s-leverage guards pass.",flush=True)
    print("The independent original padded q_b action on the unpadded s tap lies strictly in (25,27), in unit-slope marker normalization.",flush=True)

if __name__=="__main__":
    original_taps(contract())
