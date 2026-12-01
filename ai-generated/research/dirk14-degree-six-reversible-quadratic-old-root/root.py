"""Outward certificate for the regular moving ten-old pair, no numeric solver."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from flint import arb, ctx, fmpq
from gate import ev, gate

ctx.prec=768


def Q(x):
    r=Fraction(x)
    return arb(fmpq(r.numerator,r.denominator))


O,I=Q(0),Q(1)


class D:
    def __init__(self,v,g=None):
        self.v=v if isinstance(v,arb) else Q(v)
        self.g=(O,O) if g is None else tuple(g)

    @staticmethod
    def of(v):
        return v if isinstance(v,D) else D(v)

    def __add__(self,other):
        a,b=self,D.of(other)
        return D(a.v+b.v,[x+y for x,y in zip(a.g,b.g)])

    __radd__=__add__

    def __neg__(self):
        return D(-self.v,[-v for v in self.g])

    def __sub__(self,b):
        return self+-D.of(b)

    def __rsub__(self,b):
        return D.of(b)+-self

    def __mul__(self,other):
        a,b=self,D.of(other)
        return D(a.v*b.v,[x*b.v+a.v*y for x,y in zip(a.g,b.g)])

    __rmul__=__mul__

    def __truediv__(self,other):
        a,b=self,D.of(other)
        assert 0 not in b.v
        u=a.v/b.v
        return D(u,[(x-u*y)/b.v for x,y in zip(a.g,b.g)])

    def __rtruediv__(self,b):
        return D.of(b)/self


root_mid=Q("-0.2018491534678704955860220158899718059591495202810091804129705216879483285740586779725562474348899706672498872875981137294411992341")
xrad=Q("1e-115")
lo,hi=root_mid-xrad,root_mid+xrad
S=list(map(Q,[-4088,-5376,53130,-88641,61860,-19008,2112]))
assert ev(S,lo)>O and ev(S,hi)<O
assert -Q("21/104")<lo<hi<-Q("1/5")
x=lo.union(hi)

center=list(map(Q,[
 "1.657242074753764991548572814837109762240121749340474694010024898171029729789107364303775204292498785264544873169322975261853919488",
 "-0.4460224620628005012500215492505019916099159106590004655922073188422227281952843307971104377290990849665130195398700064451622208184",
]))
P=[list(map(Q,line.split())) for line in (
 "2366.85443001461583368958911104887429245040400677760932768922944710799507287668576310715507 -9213.2304108666497018241463713623267503023323373032001784911132181048870855475587522477773",
 "8161.99511828235524485664521919428509280418613022252190096036116318604620647859247754132977 1566.17011957337159163052983720678156483754683897497706836251525206573445221035172494509045",
)]
rad=Q("1e-44")
box=[(t-rad).union(t+rad) for t in center]
is_live=lambda p: 0 not in (p.v if isinstance(p,D) else p)
FF,_=gate(*[D(t) for t in center],D(x),is_live)
F,params=gate(D(box[0],(I,O)),D(box[1],(O,I)),D(x),is_live)
dot=lambda a,b:sum((t*v for t,v in zip(a,b)),O)
assert all(abs(dot(row,[u.v for u in FF]))<Q("1e-86") for row in P)
assert all(sum((abs(Q(int(i==j))-dot(row,[f.g[j] for f in F])) for j in range(2)),O)<Q("1e-13")
           for i,row in enumerate(P))
print("Strict 768-bit 2D contraction: both true old-only mod-Q remainder equations on a common real root.")

num=lambda v:v.v if isinstance(v,D) else v
out={k:([num(u) for u in v] if isinstance(v,list) else num(v)) for k,v in params.items()}
a,Y=box
assert Q("1.65")<a<Q("1.66") and -Q(".447")<Y<-Q(".445")
assert all(abs(t-v)>Q(".21") for i,t in enumerate(out["sites"]) for v in out["sites"][:i])
assert -Q("1.47e-6")<out["e2"]<-Q("1.45e-6")
assert -Q(".054")<out["detp"]<-Q(".052")
assert -Q(".021")<out["detB"]<-Q(".020")
assert all(abs(p)>Q("1e-9") for key in ("pivM","pivG") for p in out[key])
assert out["Q"][1]*out["Q"][1]-4*out["Q"][0]>Q("2.6")
print("Ten-old scalar and Gram pivots, old-site gaps, live quadratic eliminant, and both mod-Q units are uniformly guarded.")

# Replay the compatible normalized r=2 donor bank exactly. Its stored
# ninth root is unique negative, and its scalar kernel tests are algebraic.
old=Path(__file__).resolve().parent.parent/"dirk14-ten-old-degree-six"
g=run_path(str(old/"replay.py"))
c0=(I-Y)/a
p,q=[[Q(str(g[n].expand().coeff(g["X"],j))) for j in range(7)] for n in ("p","q")]
pivot=ev(p,x)*ev(q,c0)-ev(q,x)*ev(p,c0)
assert Q(".87")<c0<Q(".88")
assert abs(pivot)>Q("1e-8")
print("Reused the exact ninth compatibility; the moving tenth physical integration copy has a live literal feature pivot.")
