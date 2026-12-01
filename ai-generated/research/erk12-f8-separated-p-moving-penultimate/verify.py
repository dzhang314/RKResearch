"""Exact outward 8D penultimate contact and separate original predecessor defect."""
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
from functools import reduce
from math import prod
from contextlib import redirect_stdout
from io import StringIO
import os,runpy
import sympy as S
from flint import arb,arb_mat,fmpq,ctx
from penult_kernel import pf
from general import sys3

ctx.prec=630
here=Path(__file__).resolve().parent
def rq(x,d=1):
    a=Fraction(x)/Fraction(d)
    return fmpq(a.numerator,a.denominator)
def aQ(x,d=1):return arb(rq(x,d))
class D:
    def __init__(self,x,d=None):
        self.x=x if isinstance(x,arb) else aQ(x)
        self.d=d if d is not None else (arb(0),)*8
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
C0=(here/"center.txt").read_text().split()
C1=[row.split()for row in (here/"preconditioner.txt").read_text().splitlines()]
assert len(C0)==len(C1)==8 and all(len(row)==8 for row in C1)
Bmat=[[aQ(s)for s in row]for row in C1]
center=[aQ(s)for s in C0]
rad=rq(1,10**60)
B=[arb(rq(s),rad)for s in C0]
AD=[D(x,tuple(arb(int(i==j))for j in range(8)))for i,x in enumerate(B)]
R=pf(AD,dQ)
R0=pf([D(c)for c in center],dQ)
P=[sum(Bmat[i][j]*R0[j].x for j in range(8))for i in range(8)]
G=[[sum(Bmat[i][j]*R[j].d[k]for j in range(8))for k in range(8)]for i in range(8)]
assert all(abs(v)<aQ(1,10**91)for v in P)
assert all(sum(abs(arb(int(i==j))-a)for j,a in enumerate(row))<aQ(1,10**25)for i,row in enumerate(G))
print("actual eight-equation rational box radius 1e-60, center displacement <1e-91, contraction <1e-25")

p0=Path(os.environ.get("RK_PREFIX_PACKET",str(here.parent/"erk12-f8-separated-p-prefix-gates")))
assert sha256((p0/"verify.py").read_bytes()).hexdigest()=="267139a4d27b7deaa9650e56e68ecdd1617b00ad5174a8b2290985ce795a534f"
with redirect_stdout(StringIO()):d=runpy.run_path(str(p0/"verify.py"))
s,t=d["s"],d["t"]
# Bind the exact moving formulas without making a symbolic solve of the large quartic.
from general import oldshape
sn,tn=oldshape(s,t)
assert S.cancel(sn-d["n0"])==S.cancel(tn-d["tau"])==0

Y,lam,V,LC,dd,(a,b,theta),ratio,nu,tau,F=pf(B,aQ,"details")
assert 0 not in V[2] and 0 not in LC[2]
assert all(0 not in a-c for c in (0,1,b)) and 0 not in b and 0 not in b-1
assert a>aQ(".1417") and a<aQ(".1418") and theta>aQ("1.37306") and theta<aQ("1.37308")
order=[Y[3],arb(0),Y[5],Y[0],Y[6],Y[7],Y[1],Y[4],arb(1),Y[2]]
assert all(a+aQ(".019")<b for a,b in zip(order,order[1:]))
assert all(abs(g)>aQ(".0083") and abs(g)<aQ(".353") for g in lam)
assert all(0 not in ratio[i]for i in range(5,8))
def mul(A,B):
    C=[arb(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
for end in [arb(0),arb(1)]:
    oth=Y+[1-end]
    q=reduce(mul,([-z,arb(1)]for z in oth),[arb(1)])
    w=sum(c/(j+1)for j,c in enumerate(q))/prod(end-y for y in oth)
    assert aQ(".01")<w<aQ(".2")
rho=arb_mat(dd).det()
assert aQ("-.0000001270")<rho<aQ("-.0000001269")
print("actual ten live scalar masses and original contact guards; penultimate L/K pivot nonzero; independent preceding defect < -1.269e-7")

work=Path(os.environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
fo=work/"erk11-fourteen-joint-positive-shifts"/"opening.json"
assert sha256(fo.read_bytes()).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
import json
data=json.loads(fo.read_text())
def bf(co):
    z=arb(0)
    for c in reversed(co):z=z*theta+aQ(c)
    return z
for rat in list(data["pivots"])+[x for row in data["Pi"]for x in row]+[x for row in data["A"]for x in row]:
    num,den=rat
    assert 0 not in bf(den)
assert all(0 not in bf(v[0])for v in data["pivots"])
print("actual literal dense-five forward denominators and pivots guarded at certified theta")
from itertools import permutations
QH=lambda x:[x**(j+3)/(j+3)-x**(j+2)/(j+2)+x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)/((j+2)*(j+3))for j in range(4)]
rw=dd[-1]
for j,l in permutations(range(5,8),2):
    if (j,l)==(5,6):continue
    x=1-Y[l];q=ratio[j]/ratio[l]
    V=[a-q*b for a,b in zip(QH(1-Y[j]),QH(x))]
    v=[V[i+1]-x*V[i]for i in range(3)]
    l=[rw[i+1]-x*rw[i]for i in range(3)]
    assert any(0 not in v[i]*l[j]-v[j]*l[i]for i,j in ((0,1),(0,2),(1,2)))
print("at the fixed new exact head the other five late ordered pairs also fail a true original minor")

Q4,F10,liveG,labels,nu0,tau0,W,cof=sys3(B[:4],aQ,"details")
roots=[Y[k]for k in (5,6,7,4)]
pm=mul
def ev(P,x):
    y=arb(0)
    for c in reversed(P):y=y*x+c
    return y
