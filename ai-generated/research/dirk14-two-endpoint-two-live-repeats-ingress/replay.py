"""Exact scalar root, actual first three proper rows, and next support failures."""
from fractions import Fraction
from itertools import combinations,permutations
from pathlib import Path
import sys
from flint import arb,fmpq,ctx
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dirk14-seven-old-repeated-proper-donor"))
from physical import sig,jsig,old
from gates import ingress,evaluate,D,I,J,prod,hull,mul,num,live,solve
ctx.prec=512
def q(s,d=None):
    if d is not None:return fmpq(s,d)
    if isinstance(s,str):
        r=Fraction(s);return fmpq(r.numerator,r.denominator)
    return fmpq(s)
Z,O=arb(0),arb(1)
def sm(t):return sum(t,Z)
def dot(a,b):return sm(x*y for x,y in zip(a,b))
def box(a,d):return arb(a)+arb(0,d)
def det(A):
    w=A[0][0]*0
    for p in permutations(range(len(A))):
        xi=(-1)**sum(p[i]>p[j] for i in range(len(A)) for j in range(i+1,len(A)))
        for i,j in enumerate(p):xi*=A[i][j]
        w+=xi
    return w

class Jet:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        self.v=arb(v)
        self.g=(Z,)*3 if g is None else tuple(map(arb,g))
    def __neg__(self):return Jet(-self.v,[-u for u in self.g])
    def __add__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v+w.v,[x+y for x,y in zip(self.g,w.g)])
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
        t=self.v/w.v
        return Jet(t,[(a-t*b)/w.v for a,b in zip(self.g,w.g)])
    def __rtruediv__(self,w):return Jet(w)/self

PT=list(map(q,[
    ".14872423450099358823862378849432218065705964812492808299273908594735442",
    "-.24471209130320968413377899935964731376520447388935345096100255028956619",
    ".72491642219532648582982196085198643329180259322226143655759141561073676",
]))
MAT=[list(map(q,row.split()))for row in [
    "187.2987747881793163720382977251499669685 2465.1639438574036586619968723555789014777 -3314.7363490034909252530864535851395461394",
    "484.0528949033744493041587841432835201078 1640.0667777070389275417930084347164864937 -2091.9450485291597451567424834472560726865",
    "182.54303373018649856877314074363968905798 -772.92894717396761401815557764364153995791 -477.87141757087144554742944569191472345733",
]]
ISO=list(map(q,[
    "-.877046241193999903513042463644765661782594637484891977609536628",
    "-.609031904591910624790895477171307555920308414312436770437644802",
    ".491307583635228547882538783032150281769270956312856077653477195",
    ".901216045768831754509820626505274865502087671164697916168879949",
]))
RAD=q(1,10**42)

def check():
    assert det(MAT)
    X=[box(u,RAD)for u in PT]
    f0,_=ingress(tuple(map(arb,PT)))
    fs,_=ingress(tuple(Jet(u,[int(i==j)for j in range(3)])for i,u in enumerate(X)))
    for i,row in enumerate(MAT):
        m=list(map(arb,row))
        assert abs(dot(m,f0))<arb(RAD/2)
        assert sum(abs((i==j)-dot(m,[y.g[j]for y in fs]))for j in range(3))<arb(q(1,4))
    _,rest=ingress(X)
    P,H,P6,Q=rest
    eps=q(1,10**34)
    rr=[]
    for c in ISO:
        assert evaluate(P,arb(c-eps))*evaluate(P,arb(c+eps))<0
        rr.append(box(c,eps))
    m=[-O,O,*X,*rr,arb(q(1,5)),arb(q(3,5)),arb(q(3,5)).sqrt(),-arb(q(3,5)).sqrt()]
    assert all(abs(a-b)>arb(q(1,25))for a,b in combinations(m,2))
    assert all(-1<x<1 for x in [*X,*rr])
    kap=num(H,[O])
    w=lambda x:evaluate(kap,x)/evaluate(D(H),x)
    assert all(abs(w(x))>arb(q(1,100))for x in [-O,O,*X,*rr])
    print("Three exact scalar/third-label equations have a guarded common real root; proper clock gaps > 1/25.",flush=True)
    return X,rest,rr,w

def early(pts,P6,w):
    b,c,d=pts;U=[arb(q(3,5)),arb(q(1,5)),b,c,d]
    co=[(O-x)/2 for x in U]
    sigma=[sig(x)for x in co]
    A0=list(map(list,zip(*sigma[:3])))
    den=evaluate(P6,d)
    D0=prod([-O,Z,O],hull(b,c))
    D1=prod([-O,Z,O],hull(b,d))
    ac=I(mul(P6,J(D1)))/(den*evaluate(D1,c))
    ad=I(mul(P6,J(D0)))/(den*evaluate(D0,d))
    N=[[Z]*(i+1)for i in range(5)]
    N[4][3],N[4][4]=ac/w(d),ad/w(d)
    for i in range(2,5):
        target=[a-dot(N[i][3:],[v[j]for v in sigma[3:i+1]])for j,a in enumerate(jsig(co[i]))]
        N[i][:3]=[a[0]for a in solve(A0,[[c]for c in target])]
    for i in range(4):
        pol=[Z]*i+prod([-O,Z,O],[-b,O])
        vals=[Z,Z,*[evaluate(pol,u)for u in U[2:]]]
        rhs=I(mul(P6,J(pol)))/den
        assert all(dot(N[j],vals).contains(0)for j in (2,3))
        assert (w(d)*dot(N[4],vals)-rhs).contains(0)
    o=old();oldc,_,Ao,decoder=o.named()
    ss=arb(15).sqrt()
    cv=lambda x:sm(arb(q(str(a)))*ss**i for i,a in enumerate(x.to_list()[::-1]))
    E=[]
    Js=[]
    for j in range(7):
        pp=decoder([o.O if i==j else o.Z for i in range(7)])
        P=[cv(pp.get((k,),o.Z)) for k in range(5)]
        E.append([evaluate(P,x)for x in co])
        Js.append([sm(p*x**(k+1)/(k+1)for k,p in enumerate(P))for x in co])
    A=[list(map(cv,r))for r in Ao]+[[Jv[i]-dot(n,E0) for Jv,E0 in zip(Js,E)]+n
                                  for i,n in enumerate(N)]
    clocks=[cv(a)for a in oldc]+co
    assert len(A)==12 and all(len(row)==i+1 for i,row in enumerate(A))
    assert all((sm(r)-x).contains(0)for x,r in zip(clocks,A))
    by,size=o.trees(7);vals={():[O]*12};p={():Fraction(1)}
    for i in range(1,8):
        for t in by[i]:
            if t:
                v=[O]*12;e=Fraction(1)
                for u in t:
                    v=[o*dot(row,vals[u])for o,row in zip(v,A)]
                    e*=p[u]/size[u]
                vals[t],p[t]=v,e
            assert all((v-arb(q(p[t].numerator,p[t].denominator))*s**(i-1)).contains(0)
                       for v,s in zip(vals[t][9:],clocks[9:]))
    print("Three actual new proper rows (12-row literal prefix) pay the causal scalar read and all 85 true pure profiles.",flush=True)

def no_fourth(pts,Q,rr):
    b,c,d=pts
    A=prod([O,O],hull(*rr))
    p=I(mul(A,J(Q)))
    assert p>arb(q(3,10000))
    res=[]
    for k,t in enumerate(rr):
        P5=prod([O,O],hull(b,*[r for j,r in enumerate(rr)if j!=k]))
        test=I(mul(P5,J(mul(Q,[-t,O]))))
        assert abs(test)>arb(q(1,10**6))
        res.append('+' if test>0 else '-')
    assert res==['+','-','+','-']
    print("Same exact scalar point: early unflat mate fails (>3/10^4); all four fourth-label alternatives fail (|.|>10^-6).",flush=True)

if __name__=="__main__":
    pts,(P,H,P6,Q),r,w=check()
    early(pts,P6,w)
    no_fourth(pts,Q,r)
