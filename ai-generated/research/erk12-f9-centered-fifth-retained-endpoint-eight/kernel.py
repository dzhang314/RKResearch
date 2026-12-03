"""Literal signed square/endpoint construction; exact head, one real scalar root."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from functools import lru_cache
from math import prod
import os,sys
from flint import arb,fmpq,ctx
ctx.prec=420
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
head=repo/"erk12-f9-three-contact-rank-one-means"
if not head.exists():head=here.parent/head.name
assert sha256((head/"MANIFEST.sha256").read_bytes()).hexdigest()=="73f85f15ec3b14bac750d2916c510b90cec527e78d9e91321b06a316e49dfed9"
for row in (head/"MANIFEST.sha256").read_text().splitlines():
    h,f=row.split()
    assert sha256((head/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(head))
from build import A as A0,D,K,T,O,Z,hor,integ,rank,dot,mean,defect,sig,K3
Q=Fraction
def I(x):
    v=Q(x)
    return arb(fmpq(v.numerator,v.denominator))
def interval(a,b):
    a,b=Q(a),Q(b)
    return arb(I((a+b)/2),I((b-a)/2))
tb=("2.32880475896833447745421470406303",
    "2.32880475896833447745421470406304")
rb=("0.4388402064303251532872635",
    "0.4388402064303251532872638")
theta=interval(*tb)
rad=interval(*rb)
def kbox(a):
    z=arb(0)
    for c in reversed(a.pack()):z=z*theta+I(c)
    return z
sigma=kbox(sig)

class AD:
    __slots__=("v","d")
    def __init__(self,x,d=0):
        if isinstance(x,AD):self.v,self.d=x.v,x.d
        else:self.v,self.d=arb(x),arb(d)
    def __add__(self,x):
        x=AD(x);return AD(self.v+x.v,self.d+x.d)
    __radd__=__add__
    def __neg__(self):return AD(-self.v,-self.d)
    def __sub__(self,x):return self+-AD(x)
    def __rsub__(self,x):return AD(x)+-self
    def __mul__(self,x):
        x=AD(x);return AD(self.v*x.v,self.v*x.d+self.d*x.v)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=AD(x)
        return AD(self.v/x.v,(self.d*x.v-self.v*x.d)/(x.v*x.v))
    def __rtruediv__(self,x):return AD(x)/self
    def __pow__(self,k):
        if k==0:return AD(1)
        return AD(self.v**k,k*(self.v**(k-1))*self.d)

def mesh(r,sg):
    C=lambda x:r*0+x
    one=C(1); zero=C(0); half=one/2
    radi=[one/10,one/5,3*one/10,r]
    Y=[half**2,(half-sg)**2]+[z*z for z in radi]
    def polynomial(cs):
        f=[one]
        for a in cs:
            p=[zero]*(len(f)+1)
            for i,c in enumerate(f):
                p[i]-=a*c;p[i+1]+=c
            f=p
        return f
    ls=[]
    for i,y in enumerate(Y):
        L=Y[:i]+Y[i+1:]
        g=sum((v/(4**k*(2*k+1))for k,v in enumerate(polynomial(L))),zero)
        l=g/(2*prod((y-w for w in L),start=one));ls.append(l)
    raw4=[half+z*u for u in radi for z in (-1,1)]
    lam=[u for x in ls[2:]for u in (x,x)]
    Q=[one/(l*prod((x-y for j,y in enumerate(raw4)if j!=i),start=one))
         for i,(x,l) in enumerate(zip(raw4,lam,strict=True))]
    Q=[q/Q[0] for q in Q]
    sq=sum((l*q*q for l,q in zip(lam,Q,strict=True)),zero)
    return sq,raw4+[one-sg,one],lam+[ls[1],ls[0]/2],Q+[zero,zero],ls

@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def f_norm(t):
    return [prod((K(size(u))*dot(row,f_norm(u)[:i])for u in t),start=O)
            for i,row in enumerate(A0)]
def multi(n):
    def part(L,r,i=0):
        if not r:yield ()
        for j in range(i,len(L)):
            t=L[j]
            if size(t)>r:break
            for u in part(L,r-size(t),j):yield (t,)+u
    T=[[],[()]]
    for i in range(2,n+1):
        T.append(list(part([t for LL in T for t in LL],i-1)))
    return T
trees=multi(5); basis=[]
for j in range(1,5):
    for t in trees[j]:
        f=f_norm(t)
        if not basis or rank([*basis,f])>len(basis):basis.append(f)
assert len(basis)==6
bush=((),)*4
basis.append(f_norm(bush))
assert rank(basis)==7
chosen=next(t for t in trees[5]if rank([*basis,f_norm(t)])==8)
assert chosen==((),(((),),))
basis.append(f_norm(chosen))
cols=next(c for c in combinations(range(9),8)
          if rank([[row[i]for i in c]for row in basis])==8)
def gauss(M,b,zero,do_guard=lambda a:None,key=lambda a:bool(a)):
    A=[list(r)+[s]for r,s in zip(M,b,strict=True)]
    n=len(A)
    for j in range(n):
        k=max(range(j,n),key=lambda i:key(A[i][j]))
        A[j],A[k]=A[k],A[j]
        t=A[j][j];do_guard(t)
        A[j]=[x/t for x in A[j]]
        for i in range(j+1,n):
            q=A[i][j]
            A[i]=[x-q*y for x,y in zip(A[i],A[j],strict=True)]
    y=[zero]*n
    for j in reversed(range(n)):
        y[j]=A[j][-1]-sum((A[j][i]*y[i]for i in range(j+1,n)),zero)
    return y
cc=gauss([[r[i]for i in cols]for r in basis],
         [Z]*7+[O],Z,lambda x: bool(x)or (_ for _ in ()).throw(ValueError("exact pivot")))
chi=[Z]*9
for i,v in zip(cols,cc,strict=True):chi[i]=v
assert all(not dot(chi,f_norm(t)) for j in range(1,5)for t in trees[j])
assert dot(chi,f_norm(bush))==0 and dot(chi,f_norm(chosen))==1
psi=[a-b for a,b in zip(f_norm(chosen),f_norm(bush),strict=True)]
assert all(not dot(c,psi)for c in D)
sF=[dot(row,psi[:i])for i,row in enumerate(A0)]
sqF=[dot(row,[v*v for v in sF])for row in D]
J1=lambda f:sum((x/((i+1)*(i+2))for i,x in enumerate(f)),Z)
J2=lambda f:sum((x/((i+1)*(i+2)*(i+3))for i,x in enumerate(f)),Z)
Eprev=(0,1,5)
Eout=(0,2,3,4,5,6,7)

def construct():
    _,X,la,q,ls=mesh(rad,sigma)
    assert all(abs(l)>I("1/125")for l in la)and all(abs(l)>I("1/65")for l in ls)
    assert all(abs(a-b)>I("1/100")for i,a in enumerate(X)for b in X[:i])
    assert all(abs(v)>I("1/20")for v in q[:8]) and q[8]==arb(0) and q[9]==arb(0)
    cols=list(zip(*D,strict=True)); Jcols=list(map(integ,cols))
    p0=lambda f,x:sum(kbox(a)*x**j for j,a in enumerate(f))
    Kpow=[[Z]*j+K3 for j in range(4)]
    readings=[[p0(f,x)for x in X]for f in Kpow]+[q,[a*b for a,b in zip(q,X,strict=True)],
              [q[i]**2-p0(sqF,x)for i,x in enumerate(X)]]
    targets=[kbox(J1(f))for f in Kpow]+[arb(0),arb(0),-kbox(J1(sqF))]
    small=[[p0(f,x)for x in X]for f in (mean,defect)]+[q]
    bsmall=[kbox(J2(f))/(la[8]*(1-X[8]))for f in (mean,defect)]+[arb(0)]
    beta=la[8]*(1-X[8])/la[9]
    w8=la[9]*beta
    bout=[a-w8*r[8]for a,r in zip(targets,readings,strict=True)]
    guards=[]
    def vguard(a):
        assert not a.contains(0)
        guards.append(a)
    def sol(C,M,b):
        y=gauss([[r[i]for i in C]for r in M],b,arb(0),vguard,
                lambda a:abs(float(a.mid())))
        out=[arb(0)]*8
        for i,z in zip(C,y,strict=True):out[i]=z
        return out
    v=sol(Eprev,small,bsmall)
    W=sol(Eout,readings,bout)
    assert min(abs(x)for x in guards)>I("1/10000")
    w=[(x-la[8]*y)/la[9]for x,y in zip(W,v,strict=True)]+[beta]
    B=[ [arb(0)]*i for i in range(8) ]+[v,w]
    A=[[kbox(x)for x in r]for r in A0]
    for i,x in enumerate(X):
        z=[p0(c,x)+kbox(u)*q[i] for c,u in zip(Jcols,chi,strict=True)]
        for j,t in enumerate(B[i]):
            for k,c in enumerate(cols):z[k]-=t*p0(c,X[j])
        A.append(z+B[i])
    b=[arb(0)]*9+la
    b[0],b[7],b[8]=ls[0],ls[0]/2,ls[1]
    assert [len(row)for row in A]==list(range(19))
    for i,row in enumerate(A):
        for prev in A[:i]:
            assert any(not (v-(prev[j]if j<len(prev)else 0)).contains(0)for j,v in enumerate(row))
    c=[sum(row,arb(0)) for row in A]
    assert all((u-v).contains(0)for u,v in zip(c[9:],X,strict=True))
    return A,b,c,B,q,guards
