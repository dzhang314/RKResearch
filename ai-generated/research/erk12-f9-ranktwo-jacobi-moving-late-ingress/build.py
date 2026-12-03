"""Exact scalar crossing, causal reverse solve, and original physical tableau."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as FF
import os,sys
from flint import arb,arb_mat
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-two-mean-jacobi-causal-ingress"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="9749d942196f5a0e92902fe6cf0ab437f4abbb9fce0f8f3b073e2423561c8a3b"
for ln in (base/"MANIFEST.sha256").read_text().splitlines():
    h,f=ln.split();assert sha256((base/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from gate import (x1,x2,Az,Dz,c0,ab,cb,G,zeta,v,fstar,H,K3,
                  K,F,J,integ,hor,tmark,Pval,mul,intb,P3)
z=arb(0);o=arb(1)
pl=list(map(cb,P3))
ol,oh=map(FF,(".21806699090058",".21806699090060"))
of=Pval(pl,ab(ol))
assert of*Pval(pl,ab(oh))<0
for _ in range(205):
    mm=(ol+oh)/2;vv=Pval(pl,ab(mm))
    if vv*of<0:oh=mm
    elif vv<0 or vv>0:ol=mm;of=vv
    else:break
x2=arb(ab((ol+oh)/2),ab((oh-ol)/2))
assert x2.rad()<ab("1e-63")
class AD:
    __slots__=("v","d")
    def __init__(self,x,d=z):
        self.v=arb(x);self.d=d
    def __add__(x,y):
        return AD(x.v+y.v,x.d+y.d)
    def __neg__(x):return AD(-x.v,-x.d)
    def __sub__(x,y):return x+-y
    def __mul__(x,y):return AD(x.v*y.v,x.d*y.v+x.v*y.d)
    def __truediv__(x,y):
        assert not y.v.contains(0)
        u=x.v/y.v
        return AD(u,(x.d-u*y.d)/y.v)
    def sqrt(x):
        assert x.v>0
        u=x.v.sqrt()
        return AD(u,x.d/(2*u))
def calc(p,cv,D0,O0,sq):
    za=cv(cb(zeta));hh=cv(cb(G))
    def pmul(f,g):
        a=[D0]*(len(f)+len(g)-1)
        for i,v in enumerate(f):
            for j,w in enumerate(g):a[i+j]=a[i+j]+v*w
        return a
    def jet(xs):
        r=[O0]
        for a in xs:r=pmul(r,[-a,O0])
        return r
    def qp(f,x):
        a=f[:];b=[D0]*(len(a)-1)
        for j in reversed(range(len(b))):
            b[j]=a[j+1];a[j]=a[j]+x*b[j]
        return b,a[0]
    def ip(f):
        r=D0
        for j,a in enumerate(f):r=r+a/cv(arb(j+1))
        return r
    bnd=[D0,O0,cv(ab("1/2"))]
    low=[cv(x1),cv(x2),cv(ab(".41")),cv(ab(".77"))]
    ui=cv(ab(".36"))
    S0=jet(bnd+low+[ui,p])
    A=[]
    for j in range(3):
        f=[D0]*j+S0
        q,c=qp(f,za)
        A.append([ip(f),ip(q)+hh*c])
    c,b,a=A
    den=b[1]*c[0]-b[0]*c[1]
    S=(a[1]*c[0]-a[0]*c[1])/den
    P=(b[0]*a[1]-b[1]*a[0])/den
    dis=S*S-cv(arb(4))*P
    sd=sq(dis)
    raw=low+[(S-sd)/cv(arb(2)),(S+sd)/cv(arb(2)),ui,p]
    a,c=O0-p,O0-ui
    gu=ip(jet(bnd+raw[:6]+raw[7:]))
    gv=ip(jet(bnd+raw[:7]))
    A=(ui-za)*gv*a*a*a
    Z=(p-za)*gu*c*c*(cv(arb(3))*a-cv(arb(2))*c)
    return A-Z,raw,den,dis
def direct(p):
    return calc(ab(p),arb,z,o,lambda x:x.sqrt())
lo,hi=map(FF,(".552500355",".552500375"))
f0=direct(lo)[0];f1=direct(hi)[0]
assert f0*f1<0
for _ in range(186):
    m=(lo+hi)/2;fm=direct(m)[0]
    if fm*f0<0:hi=m
    elif (fm<0 or fm>0):lo=m;f0=fm
    else:break
x=arb(ab((lo+hi)/2),ab((hi-lo)/2))
f,array,den,disc=calc(AD(x,o),AD,AD(z),AD(o),lambda u:u.sqrt())
assert not f.d.contains(0) and abs(den.v)>ab('2.3e-9') and disc.v>ab('.71')
assert x.rad()<ab("1e-37"),x.rad()
_,X,_,_=calc(x,arb,z,o,lambda a:a.sqrt())
assert all(abs(v-w)>ab(".044")for i,v in enumerate([z,o,ab("1/2"),cb(zeta),*X])for w in [z,o,ab("1/2"),cb(zeta),*X][:i])
print("True moving late gate: outward sign bracket and nonzero derivative, p",x.str(24))
print("Eight actual off-contact clean clocks, distinct from pole and contacts by > .044")

def jetr(xs):
    f=[o]
    for x in xs:
        g=[z]*(len(f)+1)
        for i,a in enumerate(f):g[i]-=a*x;g[i+1]+=a
        f=g
    return f
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),z)
def ar(f):return list(map(cb,f))
def e(f,x):return Pval(ar(f),x)
def eq(a,b):
    q=a-b
    assert q.contains(0)and abs(q)<ab("1e-30"),q
xx=X+[o]
T=[o-y for y in xx]
nodes=[z,o,ab("1/2"),*X]
L=[]
for j,y in enumerate(nodes):
    g=jetr(nodes[:j]+nodes[j+1:])
    L.append(intb(g)/Pval(g,y))
la=L[3:]+[ab("1/8")]
L[1]-=la[-1]
assert all(abs(v)>ab(".08")for v in la[:8])
raw_k=[e(K3,y)for y in X]
H0=[[e(h,a)for a in xx]for h in H]
Gh=[[g*(e(v[:4],a)+cb(v[4])/(a-cb(zeta)))for g,a in zip(raw_k,X,strict=True)],
    [g*e(fstar,a)for g,a in zip(raw_k,X,strict=True)]]
for h,v0 in zip(H,Gh,strict=True):
    v0.append((cb(integ(J(h)))-dot(la[:8],v0))/la[8])
    for j in range(6):eq(dot(v0,[l*x**j for l,x in zip(la,T,strict=True)]),cb(integ(tmark(J(h),j))))
    eq(v0[0],z)
eq(Gh[0][1]*H0[1][0],Gh[1][1]*H0[0][0])
r=ab("1/5");t=o-r
a=T[7];b0=2*t*a/3
N=[]
for j,xj in enumerate(X):
    N.append((xj-cb(zeta))/(raw_k[j]*Pval(jetr(X[:j]+X[j+1:]),xj)))
nu=[x*(la[7]*a*a/(2*t*N[7]))for x in N]+[z]
Eh0,Eh1=H0
D2=Eh0[0]*Eh1[1]-Eh1[0]*Eh0[1]
assert not D2.contains(0)
def tw(u,v):return [(u*Eh1[1]-v*Eh0[1])/D2,(Eh0[0]*v-Eh1[0]*u)/D2]
lamW=[[l*x**j for l,x in zip(la,T,strict=True)]for j in range(4)]
Phi=[[l*x-u for l,x,u in zip(la,T,nu,strict=True)],
     [l*x*x/2-t*u for l,x,u in zip(la,T,nu,strict=True)],
     [l*x*x*x/3-b0*u for l,x,u in zip(la,T,nu,strict=True)]]
Q=arb_mat([r[6:]for r in lamW[:3]])
assert not Q.det().contains(0)
raw0=[[z]*9 for _ in range(6)]
raw0[1][0]=Gh[0][1]/Eh0[0]
for i in range(2,6):
    raw0[i][:2]=tw(Gh[0][i],Gh[1][i])
Sdirs=[]
for i in range(3,6):
    for j in range(2,i):
        d=[[z]*9 for _ in range(6)]
        d[i][j]=o
        d[i][:2]=tw(-Eh0[j],-Eh1[j])
        Sdirs.append(d)
assert len(Sdirs)==6
def complete(A,base):
    B=[r[:]for r in A]+[[z]*9 for _ in range(3)]
    for j in range(6):
        Z=[(P[j]if base else z)-dot(w[:6],[r[j]for r in A])
           for w,P in zip(lamW[:3],Phi,strict=True)]
        s=Q.solve(arb_mat([[v]for v in Z]))
        for i in range(3):B[6+i][j]=s[i,0]
    if base:
        B[7][6]=Phi[1][6]/lamW[1][7]
        B[8][6]=(Phi[0][6]-lamW[0][7]*B[7][6])/lamW[0][8]
        B[8][7]=Phi[0][7]/lamW[0][8]
    return B
B0=complete(raw0,True)
SD=[complete(b,False)for b in Sdirs]
def apply(w,B,f):return dot(w,[dot(b,f)for b in B])
B=B0
for w,p in zip(lamW[:3],Phi,strict=True):
    for j in range(9):eq(dot(w,[b[j]for b in B]),p[j])
for i in range(9):
    assert all(B[i][j]==z for j in range(i,9))
    for h,g in zip(H0,Gh,strict=True):eq(dot(B[i],h),g[i])
assert all(any(not (v0-(rp[j]if j<len(rp)else z)).contains(0)
               for j,v0 in enumerate(ri))for i,ri in enumerate(B)for rp in B[:i])
print("Actual causal last-three-row Vandermonde, strict first two reads, full high images")
tap=-t/la[8]
old=2
D=[list(map(ab,C))for C in Dz]
def evalpoly(f,x):return Pval(f,x)
cols=list(zip(*D,strict=True))
E=[[evalpoly(f,x)for x in xx]for f in cols]
JE=[[evalpoly([z]+[a/(j+1)for j,a in enumerate(f)],x)for x in xx]for f in cols]
A=[list(map(ab,a))for a in Az]
for i,row in enumerate(B):
    if i==8:
        F0=list(map(ab,Az[old]))+[z]*(9-len(Az[old]))
        A.append([a+dot(nu,v)for a,v in zip(F0,E,strict=True)]+[-v for v in nu[:8]])
    pre=[v[i]-dot(row,u)for v,u in zip(JE,E,strict=True)]
    if i==8:pre[old]-=tap
    A.append(pre+row[:i]+([tap]if i==8 else []))
b=[z]*9+la[:8]+[-o,la[8]]
b[0],b[7],b[8]=L[0],L[2],L[1]
b[old]=o
assert [len(a)for a in A]==list(range(19))
for row,x in zip(A,list(map(ab,c0))+X+[r,o],strict=True):eq(sum(row,z),x)
assert all(any(not (v-(pp[j]if j<len(pp)else z)).contains(0)
               for j,v in enumerate(rr))for i,rr in enumerate(A)for pp in A[:i])
print("Nineteen distinct physical strict rows reconstructed")
