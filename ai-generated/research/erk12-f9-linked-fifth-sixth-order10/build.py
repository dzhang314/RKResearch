"""Literal strict 19-stage linked fifth/sixth method over one quadratic field."""
from pathlib import Path
import os,json
from math import isqrt, prod
from sys import argv
from hashlib import sha256
from flint import fmpq as Q, fmpq_poly
HERE=Path(__file__).resolve().parent
R=Path(os.environ.get("RK_RESEARCH_DIR", HERE.parent))
src=(R/"erk12-f9-two-independent-sixth-means/literal.json").read_bytes()
assert sha256(src).hexdigest()=="92b72bfeb31eb31a0376d543f5d0a65702dc560723d823b5481a62f542f43ab7"

def solve(M, y, init=None):
    num=len(M[0])
    m=[list(r)+[v] for r,v in zip(M,y,strict=True)]
    ps=[]
    for j in range(num):
        k=len(ps)
        i=next((i for i in range(k,len(m)) if m[i][j]),None)
        if i is None: continue
        m[k],m[i]=m[i],m[k]
        c=m[k][j]
        m[k]=[v/c for v in m[k]]
        for i in range(k+1,len(m)):
            a=m[i][j]
            if a: m[i]=[x-a*y for x,y in zip(m[i],m[k],strict=True)]
        ps.append(j)
        if len(ps)==len(m): break
    if any(r[-1] for r in m[len(ps):]):
        raise ValueError(("inconsistent",len(ps),len(M),num))
    x=[m[0][0]*0]*num if init is None else list(init)
    for j,r in reversed(list(zip(ps,m))):
        x[j]=r[-1]-sum(r[k]*x[k] for k in range(j+1,num))
    assert [sum(a*b for a,b in zip(row,x,strict=True)) for row in M]==list(y)
    return x,ps

xpoly=fmpq_poly([0,1])
oldnodes=(Q(0),Q(1),Q(2))
K=prod((xpoly-u for u in oldnodes))
qnodes=list(map(Q,("6/125","39/250","31/100","49/100","84/125")))
N5=prod(xpoly-u for u in qnodes)
mm=[(K*N5*xpoly**j).integral()(1) for j in range(4)]
(Q0,Q1),_=solve([mm[:2],mm[1:3]],[-mm[2],-mm[3]])

class F:
    __slots__=("a","b")
    def __init__(self,a=0,b=0):
        if type(a) is F: self.a,self.b=a.a,a.b
        else:self.a,self.b=Q(a),Q(b)
    def __bool__(self):return bool(self.a or self.b)
    def __repr__(self):return f"F({self.a!s},{self.b!s})"
    def __eq__(self,y):
        y=F(y);return self.a==y.a and self.b==y.b
    def __add__(self,y):
        y=F(y);return F(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self):return F(-self.a,-self.b)
    def __sub__(self,y):return self+-F(y)
    def __rsub__(self,y):return F(y)+-self
    def __mul__(self,y):
        y=F(y)
        return F(self.a*y.a-self.b*y.b*Q0,
                 self.a*y.b+self.b*y.a-self.b*y.b*Q1)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=F(y)
        n=y.a*y.a-y.a*y.b*Q1+y.b*y.b*Q0
        assert n
        return self*F((y.a-y.b*Q1)/n,-y.b/n)
    def __rtruediv__(self,y):return F(y)/self
    def __pow__(self,k):
        a,b=F(1),self
        while k:
            if k&1:a=a*b
            k//=2;b=b*b
        return a
    def bounds(self):
        u,v=self.a+self.b*yl,self.a+self.b*yh
        return min(u,v),max(u,v)
    def within(self, lo, hi):
        l,h=self.bounds()
        return Q(lo)<l<=h<Q(hi)

Z,O=F(),F(1)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Z)
def mul(f,g):
    h=[Z]*(len(f)+len(g)-1)
    for i,u in enumerate(f):
        for j,v in enumerate(g):
            h[i+j]+=u*v
    return h
def ev(f,x):
    y=Z
    for a in f[::-1]:y=y*x+a
    return y
def intg(f,x=O):return sum((t*x**(j+1)/(j+1) for j,t in enumerate(f)),Z)
def powers(f,n):return [f**j for j in range(n)]
y0,y1=F(0,1),F(-Q1,-1)
ratio=F(Q(716,1045))
base=[F(q) for q in qnodes]
nodes=[F(q)for q in oldnodes]+base+[y0,y1]
wp=[]
for i,x in enumerate(nodes):
    p=[O]
    for j,y in enumerate(nodes):
        if j!=i:p=mul(p,[-y,O])
    wp.append(intg(p)/ev(p,x))
assert all(sum(w*x**j for w,x in zip(wp,nodes,strict=True))==F(1)/(j+1) for j in range(12))

# Warm chronology: a genuine off-rule pair at its resonant physical clock.
ord0=[-1,3,4,-2,5,6,7,8,9,1]
raw=[ratio if j<0 else nodes[j] for j in ord0]
T=[O-x for x in raw]
la0=F(Q(1,12))
la=[F(Q(1,13)) if j==-1 else F(Q(-1,13)) if j==-2 else la0 if j==1 else wp[j] for j in ord0]
d=[F(Q(1,17)) if j<0 else Z for j in ord0]
# Early modes in the degree-five head. The scale of chi_f is physical.
chis0=[F(z)for z in ("-12","0","125","625/2","375/2","-4023/8","135/8","-128","1")]
chisf=[F(z)*2 for z in ("-1/10","0","5/6","35/72","145/72","9/80","-45/16","-8/15","0")]
H=json.loads(src)
A0=[[F(u)*2 for u in r]for r in H["A"]]
D=[[F(u)/F(2)**j for u in r]for j,r in enumerate(H["D"])]
kp=[mul(list(map(F,K)),[Z]*j+[O]) for j in range(5)]
TT=[O,-O]
h=[mul(list(map(F,K)),[F(-2),F(Q(9,2))]),
   mul(list(map(F,K)),[F(32),F(-75),F(Q(45,4))])]
# h is the scaled image of K_original(9X-2) and K_original(45XÂ²-150X+32) up to harmless nonzero factors.
d0=[la[i]*T[i] for i in range(10)]
W0=d0
KX=[[ev(f,x) for x in raw] for f in kp]
HX=[[ev(f,x) for x in raw] for f in h]
def pay(f,j,scale=1):
    p=[O]
    for _ in range(j):p=mul(p,TT)
    return intg(mul(p,f))/scale

def functional(j):
    return [la[i]*T[i]**j for i in range(10)]

def component(m,i):
    return [F(k==i) for k in range(m)]

def pickW1():
    M=KX+[d,component(10,8),component(10,9),component(10,7)]
    rhs=[pay(f,2,2) for f in kp]+[Z,Z,Z,F(Q(1,127))]
    return solve(M,rhs)[0]

def pickEarly():
    W1=pickW1()
    W2,R=[Z]*10,[Z]*10
    B=[[Z]*10 for _ in range(10)]
    # Solve suffix columns first. There are at most three actual receivers for them.
    for j in (6,7,8):
        ix=list(range(j+1,10))
        M=[[la[i]for i in ix]]
        yy=[W0[j]]
        if j!=8:
            M.append([la[i]*T[i]for i in ix]);yy.append(W1[j])
        xx,_=solve(M,yy)
        for i,v in zip(ix,xx,strict=True):
            B[i][j]=v
        W2[j]=sum(la[i]*T[i]**2*B[i][j]for i in ix)
        R[j]=sum(W1[i]*B[i][j]for i in ix)
    for row,s in [(W2,3),(R,6)]:
        MM=[v[:6] for v in KX[:4]]+[d[:6]]
        yy=[pay(f,3,s)-dot(row,ex) for f,ex in zip(kp[:4],KX[:4],strict=True)]+[-dot(row,d)]
        xx,piv=solve(MM,yy)
        row[:6]=xx
        assert len(piv)==5
    uj=[(i,j) for j in range(6) for i in range(j+1,10)]
    data=[(la,W0),(functional(1),W1),(functional(2),W2),(W1,R)]
    M=[]; y=[]
    for j0 in range(6):
        for l,w in data:
            M.append([l[i] if j==j0 else Z for i,j in uj])
            y.append(w[j0])
    for l,scale in [(functional(3),4),(W2,12),([W1[i]*T[i] for i in range(10)],8),(R,24)]:
        for f,x in zip(h,HX,strict=True):
            ell=F(Q(51,5))*f[1]+F(Q(12,5))*f[2]
            x=[v-ell*w for v,w in zip(x,d,strict=True)]
            M.append([l[i]*x[j] for i,j in uj])
            # continuous scalings: T^3J, T^2 J^2, T J(TJ), T J^3.
            value=pay(f,4,scale)
            y.append(value-sum(l[i]*B[i][j]*x[j] for i in range(10) for j in range(6,i)))
    sol,piv=solve(M,y)
    assert (len(uj),len(M),len(piv)) == (39,32,32)
    for (i,j),u in zip(uj,sol,strict=True):
        B[i][j]=u
    for l,w in data:
        assert [dot(l,[B[i][j] for i in range(10)])for j in range(10)]==w
    Ba=[dot(r,d)for r in B]
    assert any(Ba)
    return B,Ba,W1,W2,R

def assemble(B,Ba,enhance=True):
    A=[list(r)for r in A0]
    for i,x in enumerate(raw):
        I=[intg([D[k][j]for k in range(5)],x)for j in range(9)]
        vals=[[ev([D[k][j]for k in range(5)],y)for j in range(9)]for y in raw[:i]]
        a=[I[j]-sum(B[i][k]*vals[k][j]for k in range(i))+
           (d[i]*chisf[j]-Ba[i]*chis0[j] if enhance else Z)for j in range(9)]
        A.append(a+B[i][:i])
        assert sum(A[-1])==x
    b=[Z]*9+la
    b[0]=wp[0];b[7]=wp[1]-la0;b[8]=wp[2]
    assert [len(r) for r in A]==list(range(19))
    assert all(A[i]+[Z]*(j-i)!=A[j] for i in range(19)for j in range(i+1,19))
    return A,b


def rootpoly(x):
    return x*x+Q1*x+Q0


disc=Q1*Q1-4*Q0
assert disc>0
n,d0_ = int(disc.numerator),int(disc.denominator)
assert isqrt(n)**2!=n or isqrt(d0_)**2!=d0_
yl,yh=Q("8307/10000"),Q("8308/10000")
assert rootpoly(yl)>0>rootpoly(yh)
assert rootpoly(Q("9459/10000"))<0<rootpoly(Q("9461/10000"))
assert 2*yh+Q1<0
for _ in range(260):
    a0=(yl+yh)/2
    if rootpoly(a0)>0:yl=a0
    else:yh=a0


def text_pair(u):
    return [str(u.a),str(u.b)]


def literal_data():
    B,Ba,W1,W2,R0=pickEarly()
    A,b=assemble(B,Ba)
    assert all(la[i].bounds()[0]>0 for i in range(10) if ord0[i]!=-2)
    assert la[3]==-la[0] and raw[0]==raw[3]
    assert all(c.within("0","1") for c in raw[:-1])
    assert all(any(f.bounds()[0]>0 or f.bounds()[1]<0 for f in [x-y])
               for i,x in enumerate(raw) for j,y in enumerate(raw) if i>j and (j,i)!=(0,3))
    assert Ba[1].within("2468/100000","2470/100000")
    assert sum(v!=0 for v in b)==13
    assert [dot(l,d)for l in (la,W0,W1,W2,R0)]==[Z]*5
    assert all(A[j]+[Z]*(i-j)!=A[i] for i in range(19)for j in range(i))
    out={"quadratic":[str(Q0),str(Q1),"1"],"root_interval":["8307/10000","8308/10000"],
         "A":[list(map(text_pair,r))for r in A],"weights":list(map(text_pair,b))}
    return out,B,Ba,W1,W2,R0


if __name__=="__main__":
    out,B,Ba,W1,W2,R0=literal_data()
    txt=json.dumps(out,sort_keys=True,separators=(",",":"))+"\n"
    if len(argv)>1:
        assert argv[1:]==["--emit"]
        (HERE/"literal.json").write_text(txt)
    else:
        assert (HERE/"literal.json").read_text()==txt
    print("irreducible quadratic, two disjoint outward real brackets, seven distinct noncontact singleton clocks")
    print("all twelve scalar degrees exact; actual shared clock 716/1045 with opposite masses 1/13")
    print("actual late-column then rank-32 chronological solve on 39 free-entry locations")
    print("nineteen strict different literal rows; thirteen live ordinary weights")
    print("actual nonzero Ba[1] in (0.02468, 0.02470), zero-based; both added rows checked")
