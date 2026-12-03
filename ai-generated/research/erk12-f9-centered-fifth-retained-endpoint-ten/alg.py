"""Small exact coefficient algebra of the existing symmetric radius."""
from hashlib import sha256
from pathlib import Path
import os,sys
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-centered-fifth-retained-endpoint-eight"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="25bc3e9943442ba48518184f9cb7cfabd4ab5909e662718970a6fb6e57e3853a"
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,f=line.split()
    assert sha256((base/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from kernel import (K,O,Z,hor,integ,rank,dot,J1,J2,A0,D,chi,sF,sqF,psi,sig,K3,mean,defect,
                    multi,gauss,size,ctx,rad,rb,tb,mesh,AD,I,arb)
from math import prod
from build import pmul

def tr(p):
    while len(p)>1 and not p[-1]:p.pop()
    return p
def minus(a,b):
    n=max(len(a),len(b));return tr([(a[i]if i<len(a)else Z)-(b[i]if i<len(b)else Z)for i in range(n)])
def plus(a,b):return minus(a,[-z for z in b])
def scale(a,b):return tr([x*b for x in a])
def poly(xs):
    p=[O]
    for x in xs:p=pmul(p,[-x,O])
    return p
def integ_y(p,k=0):
    return sum((a/(4**(i+k)*(2*(i+k)+1))for i,a in enumerate(p)),Z)
p0=K("1/4");p1=(K("1/2")-sig)**2
fixed=[K(i*i)/100 for i in range(1,4)]
h=[p0,p1]+fixed
Glast=integ_y(poly(h))
assert Glast
G=[]
for i in range(3):
    p=poly(h[:i+2]+h[i+3:])
    G.append([integ_y(p,1),-integ_y(p)])
def mul(p):
    f=[O]
    for a in p:f=pmul(f,a)
    return f
P=scale(mul([poly([p0,p1]),*G]),1/Glast)
for i,x in enumerate(fixed):
    d=prod((x-v for j,v in enumerate(fixed)if j!=i),start=O)
    P=minus(P,scale(mul([poly([Z]+fixed[:i]+fixed[i+1:]),*G[:i],*G[i+1:]]),
                    (x-p0)*(x-p1)/(x*d)))
assert len(P)==6
Praw=P[:]
roots=[Z,*h]
for i,x in enumerate(h):
    f=poly(h[:i]+h[i+1:])
    y0,y1=integ_y(f,1),integ_y(f)
    if y1:roots.append(y0/y1)
removed=[]
for x in roots:
    while len(P)>1 and not hor(P,x):
        W=P[:];P=[Z]*(len(W)-1)
        for j in reversed(range(len(P))):
            P[j]=W[j+1]
            W[j]+=x*P[j]
        assert not W[0]
        removed.append(x)
assert removed==fixed
P=scale(P,1/P[-1])
Q=[]
for a in P:Q.extend([a,Z])
Q.pop()
def div(A,B):
    A=tr(list(A));B=tr(list(B))
    assert B[-1]
    if len(A)<len(B):return [Z],A
    L=[Z]*(len(A)-len(B)+1)
    t=B[-1].inv()
    while len(A)>=len(B) and A[-1]:
        a=A[-1]*t;j=len(A)-len(B);L[j]=a
        for k,b in enumerate(B):
            A[j+k]-=a*b
        A=tr(A)
    return tr(L),A
class R:
    __slots__=("a",)
    def __init__(self,x=0):
        if isinstance(x,R):self.a=x.a
        elif isinstance(x,(tuple,list)):
            self.a=div(list(x),Q)[1]if len(x)>=len(Q)else tr(list(x))
        else:self.a=[K(x)]
    def __bool__(self):return len(self.a)>1 or bool(self.a[0])
    def __eq__(self,b):return self.a==R(b).a
    def __add__(self,b):return R(plus(self.a,R(b).a))
    __radd__=__add__
    def __neg__(self):return R([-a for a in self.a])
    def __sub__(self,b):return R(minus(self.a,R(b).a))
    def __rsub__(self,b):return R(b)-self
    def __mul__(self,b):return R(pmul(self.a,R(b).a))
    __rmul__=__mul__
    def __pow__(self,n):
        if n<0:return self.inv()**-n
        a=self;z=R(1)
        while n:
            if n&1:z=z*a
            a=a*a;n//=2
        return z
    def inv(self):
        if len(self.a)==1:return R(1/self.a[0])
        d,e=Q[:],self.a[:]
        a,b=[Z],[O]
        while e[-1]:
            f,g=div(d,e)
            d,e=e,g
            a,b=b,minus(a,pmul(f,b))
        assert len(d)==1 and d[0],("nonunit",len(d)-1)
        return R(scale(a,d[0].inv()))
    def __truediv__(self,b):return self*R(b).inv()
    def __rtruediv__(self,b):return R(b)*self.inv()
    def pack(self):return [a.pack()for a in self.a]
R0,R1,rr=R(0),R(1),R([Z,O])
if __name__=="__main__":
    print("Exact raw square numerator degree",len(Praw)-1,"guarded factors",len(removed),"radius algebra degree",len(Q)-1)
    S,X,la,q,ls=mesh(rr,R(sig))
    assert S==0
    print("Signed scalar square identity checked exactly in the radius quotient")
