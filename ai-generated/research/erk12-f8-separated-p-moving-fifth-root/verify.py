"""Outward contraction and real, signed live geometry for the separated-p fifth gate."""
from flint import arb, fmpq, ctx
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from functools import reduce
from math import prod
import os,runpy
import sympy as S
from kernel import sys3

ctx.prec=410
def rq(x,d=1):
    a=Fraction(x)/Fraction(d)
    return fmpq(a.numerator,a.denominator)
def aQ(x,d=1):return arb(rq(x,d))
class D:
    def __init__(self,x,d=None):
        self.x=x if isinstance(x,arb) else aQ(x)
        self.d=d if d is not None else (arb(0),arb(0),arb(0))
    @staticmethod
    def co(y):return y if isinstance(y,D) else D(y)
    def __add__(self,y):
        y=self.co(y)
        return D(self.x+y.x,tuple(a+b for a,b in zip(self.d,y.d)))
    __radd__=__add__
    def __neg__(self):return D(-self.x,tuple(-a for a in self.d))
    def __sub__(self,y):return self+-self.co(y)
    def __rsub__(self,y):return self.co(y)+-self
    def __mul__(self,y):
        y=self.co(y)
        return D(self.x*y.x,tuple(a*y.x+self.x*b for a,b in zip(self.d,y.d)))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.co(y)
        assert 0 not in y.x
        x=self.x/y.x
        return D(x,tuple((a-x*b)/y.x for a,b in zip(self.d,y.d)))
    def __rtruediv__(self,y):return self.co(y)/self
    def __pow__(self,k):
        assert isinstance(k,int) and k>=0
        return D(1) if k==0 else D(self.x**k,tuple(k*self.x**(k-1)*a for a in self.d))

def dQ(x,d=1):return D(aQ(x,d))
C0=(
"1.81989645519342890910083114075361862855702407256555740161087523024494906678743175437373384169375795987",
"-0.0290839257283807135608021849791339020847438647877679590531192922675601036921910400755993530123953913665",
"0.858528736671712995631880876201895082245443937629439321800891071338939724319128658625576328383793124937",
)
PRE=(
("309.1268541516533400418835196726545285962","-0.002305634829685761315616805718332986913224","-288.7499630298436176852242537106609460014"),
("-2226.39071442695575230495962284392873137","0.001363455164645521591283060234374854760244","170.7545459130236101280047384044064236333"),
("-930.4262571724822111039141805665667288744","0.1719372794435638034595621702969019627515","782.1559037797116185318220328338736948589"),
)
Bmat=[[aQ(j)for j in row]for row in PRE]
rad=rq(1,10**60)
center=[aQ(a)for a in C0]
B=[arb(rq(x),rad)for x in C0]
dX=[D(x,tuple(arb(int(i==j))for j in range(3)))for i,x in enumerate(B)]
F=sys3(dX,dQ)
F0=sys3([D(x)for x in center],dQ)
move=[sum(P*fx.x for P,fx in zip(row,F0))for row in Bmat]
grad=[[sum(P*fx.d[j] for P,fx in zip(row,F)) for j in range(3)]for row in Bmat]
assert all(abs(x)<aQ(1,10**88)for x in move)
assert all(sum(abs(arb(int(i==j))-g[j])for j in range(3))<aQ(1,10**35)for i,g in enumerate(grad))
assert all(0 not in x.x for x in sys3(dX,dQ,"pivots"))
print("rational 3D box radius 1e-60, outward Newton displacement <1e-88, contraction norm <1e-35, actual Gauss pivots live")

# Independently specialize the separated-p high-prefix formulas at s=3.
Sroot=Path(os.environ.get("RK_PREFIX_PACKET",str(Path(__file__).resolve().parent.parent/"erk12-f8-separated-p-prefix-gates")))
assert sha256((Sroot/"verify.py").read_bytes()).hexdigest()=="267139a4d27b7deaa9650e56e68ecdd1617b00ad5174a8b2290985ce795a534f"
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    p2=runpy.run_path(str(Sroot/"verify.py"))
s,t=p2["s"],p2["t"]
assert S.cancel(p2["n0"].subs(s,3)-t*t*(6*t**3+23*t*t-262*t+486)/253)==0
assert S.cancel(p2["tau"].subs(s,3)+4*(3*t*t+23*t-48)/(7*t-18))==0

Q4,F10,liveG,labels,nu,tau,W,cof=sys3(B,aQ,"details")
p,t,s,v,u=labels
assert p>aQ(".34667") and p<aQ(".34669")
assert s>aQ("1.04002") and s<aQ("1.04004")  # exact exterior s
assert v>aQ("-.02909") and v<aQ("-.02908")
assert 0 not in nu and tau>aQ("2.8845") and tau<aQ("2.8846")
assert all(0 not in z for z in liveG)
def pm(A,B):
    C=[arb(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def ev(pol,y):
    a=arb(0)
    for c in reversed(pol):a=a*y+c
    return a
Is=(
("0.14419277931391168282","0.14419277931391168283"),
("0.38807660867116541108","0.38807660867116541110"),
("0.60197233885654732261","0.60197233885654732263"),
("0.85852873667171299562","0.85852873667171299564"),
)
AB=[(aQ(a),aQ(b))for a,b in Is]
for a,b in AB:
    z,q=ev(Q4,a),ev(Q4,b)
    assert z<0<q or q<0<z
assert AB[-1][0]<u<AB[-1][1]
assert all(0<q<p or p<q for a,b in AB for q in (a,b))
def interval(a,b):
    f,h=rq(a),rq(b)
    return arb((f+h)/2,(h-f)/2)
roots=[interval(a,b)for a,b in Is]
# The same four actual roots are counted by the fourth-degree leading coefficient.
assert Q4[-1]>0
nodes=[v,arb(0),roots[0],p,roots[1],roots[2],t,u,arb(1),s]
assert all(a+aQ(".028") < b for a,b in zip(nodes,nodes[1:]))
sign=[]
for j,x in enumerate(nodes):
    others=[z for i,z in enumerate(nodes)if i!=j]
    F=reduce(pm,([-c,arb(1)]for c in others),[arb(1)])
    b=sum(c/(i+1)for i,c in enumerate(F))/prod(x-y for y in others)
    assert abs(b) > aQ(".009") and abs(b)<aQ(".27")
    sign.append(1 if b>0 else -1)
print("four simple free coordinates in exact rational brackets, physical mesh separation >.028, signed masses",sign)
assert sign==[-1,1,1,1,1,-1,1,1,1,-1]
