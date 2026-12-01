"""Outward exact common-root certificate; all data centers are rationals."""
from fractions import Fraction
from itertools import combinations
from flint import arb,fmpq,ctx
from gates import geometry,evaluate,D,I,prod,hull,live
ctx.prec=768
def q(s,d=None):
    if d is not None:return fmpq(s,d)
    if isinstance(s,str):
        a=Fraction(s);return fmpq(a.numerator,a.denominator)
    return fmpq(s)
def dot(a,b):return sum(c*d for c,d in zip(a,b))
def box(a,r):return arb(a)+arb(0,r)

class Jet:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        self.v=arb(v)
        self.g=(arb(0),arb(0))if g is None else tuple(map(arb,g))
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
        a=Jet(1)
        for _ in range(k):a*=self
        return a

POINT=list(map(q,[
    "0.16903167571475378264932396972721884091775172639748833035234411679010012638385181312950536550635352060259512644422786261414463456179804924613",
    "0.62716104610805455594479799093685143666832423513432650417527476797136636730004117213391278232969523253238922025700236528536563982261363997361",
]))
PRE=[list(map(q,row.split()))for row in [
    "-71.3391840551461778191507875565997807112448 3.045933481740274832114979299599873829236",
    "297.3890862349205941482573897273507199294371 21.166274386327325771625955610929560002515",
]]
FIX=list(map(q,("-3/5","-1/4","9/20","22/25")))
RAD=q(1,10**95)
ISO=list(map(q,[
    "-0.87417061233340304739442714433676019033520143496153210470241002381315632984036467726634757392745036546072642802691885771910074967047",
    "-0.222899703400464108593683251026055843262516408373099284822343861969770064914181034789980507719834489628847221819859963239340211993577",
    "0.66759946558329700466858876222219695595999817151534787611558880168547141657844742118563845303902234381461016250699465268590690934114",
]))

def raw_points(s,z,J):
    a,r,t,y=map(J,FIX)
    return a,r,s,t,z,y

def check():
    assert PRE[0][0]*PRE[1][1]-PRE[0][1]*PRE[1][0]
    X=list(map(arb,POINT));B=[box(c,RAD)for c in POINT]
    F0,_=geometry(raw_points(*X,arb))
    FF,_=geometry(raw_points(Jet(B[0],(1,0)),Jet(B[1],(0,1)),Jet))
    for i,A in enumerate(PRE):
        V=list(map(arb,A))
        assert abs(dot(V,F0))<arb(RAD/2)
        assert sum(abs((i==j)-dot(V,[v.g[j]for v in FF]))for j in range(2))<arb(q(1,4))
    TT=raw_points(*B,arb)
    _,D0=geometry(TT)
    P,HP,k,*_=D0
    assert live(D0[9])
    roots=[]
    eps=q(1,10**85)
    for c in ISO:
        assert evaluate(P,arb(c-eps))*evaluate(P,arb(c+eps))<0
        roots.append(box(c,eps))
    ys=[arb(-1),arb(1),*TT,*roots]
    forbid=[arb(q(1,5)),arb(q(3,5)),arb(q(3,5)).sqrt(),-arb(q(3,5)).sqrt(),arb(0)]
    assert all(abs(c-d)>arb(q(1,100))for c,d in combinations(ys+forbid,2))
    assert all(-1<c<1 for c in [*TT,*roots])
    assert all(live(evaluate(k,x))and live(evaluate(D(HP),x))for x in ys)
    a=TT[0]
    assert live(I(prod([-arb(1),arb(0),arb(1)],hull(arb(q(1,5)),arb(q(3,5)),a))))
    print("Exact simultaneous two-gate root: displacement < radius/2 and derivative norm < 1/4.",flush=True)
    print("Three isolated proper cubic fillers, all scalar weights/separations and nonzero actual s leverage certified.",flush=True)
    return TT,D0,roots
