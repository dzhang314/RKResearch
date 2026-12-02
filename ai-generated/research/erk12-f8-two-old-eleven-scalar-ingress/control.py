"""Exact real literal 20-row two-pair eleven-site control and action-rank certificate."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import os
import sys
import sympy as S

base=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
Fpath=base/"erk12-f8-triple-shared-rankdrop-eleven"
assert sha256((Fpath/"verify.py").read_bytes()).hexdigest()=="ec840fd4d1551acd50ecbba7a54a1442b758acddfc50109a9e333720590b381a"
assert sha256((Fpath/"old.py").read_bytes()).hexdigest()=="3ee453e0333a92e552abcc1bf170934ebace0bf72323800c4862f3d03ddbedb3"
sys.path.insert(0,str(Fpath))
from verify import F0,DF0,attach,name

bq=-Q(233036872919,239437872124)
aq=Q(737438999361,3292270741705)
rad=bq*bq-4*aq
assert rad==Q(14700630040058580502421,286652473036344881356880)>0
assert isqrt(rad.numerator)**2!=rad.numerator or isqrt(rad.denominator)**2!=rad.denominator
sr=S.sqrt(S.Rational(rad))
K=S.QQ.algebraic_field(sr)
Z,O=K.zero,K.one
def ct(x,d=1):return K.convert(S.Rational(Q(x)/Q(d)))
sr=K.from_sympy(sr)
lo,hi=(-ct(bq)-sr)/2,(-ct(bq)+sr)/2

def sg(x):
    coeff=[Q(int(z.numerator),int(z.denominator))for z in x.to_list()]
    if not coeff:return 0
    if len(coeff)==1:return 1 if coeff[0]>0 else -1
    a,b=coeff
    if a*b>=0:return 1 if a+b>0 else -1
    return (1 if a>0 else -1)*(1 if a*a*rad>b*b else -1)

def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Z)

def mul(f,g):
    r=[Z]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):r[i+j]+=a*b
    return r

def nd(ys):
    r=[O]
    for y in ys:r=mul(r,[-y,O])
    return r

def ev(f,x):
    p=Z
    for a in reversed(f):p=p*x+a
    return p

def J(f,x=O):return x*ev([v/(i+1)for i,v in enumerate(f)],x)

def ext(r,n):return list(r)+[Z]*(n-len(r))

def rs(A,b):
    M=[list(r)+[w]for r,w in zip(A,b)]
    for j in range(len(A)):
        p=next(i for i in range(j,len(A))if M[i][j]!=Z)
        M[j],M[p]=M[p],M[j]
        d=M[j][j]
        M[j]=[x/d for x in M[j]]
        for i in range(len(A)):
            if i!=j:
                q=M[i][j]
                M[i]=[a-q*b for a,b in zip(M[i],M[j])]
    v=[r[-1]for r in M]
    assert all(dot(r,v)==w for r,w in zip(A,b))
    return v

p,s,u,t,r,a,f=[ct(x)for x in [Q(1,5),Q(1,10),Q(4,25),Q(4,5),Q(9,10),Q(1,20),Q(19,20)]]
Y=[p,s,u,t,r,a,f,lo,hi]
allY=[Z,*Y,O]
order=[Z,a,s,u,p,lo,hi,t,r,f,O]
assert all(sg(v-x-ct(4,100))>=0 for x,v in zip(order,order[1:]))
N=nd(allY)
assert J(N)==Z
gg,m=[],[]
for i,y in enumerate(allY):
    P=nd(x for j,x in enumerate(allY)if i!=j)
    gg.append(J(P));m.append(gg[-1]/ev(P,y))
assert all(v!=Z for v in m)
assert all(dot(m,[x**j for x in allY])==O/(j+1)for j in range(12))
g=gg[1:-1]; weights=m[1:-1]
s0,u0,a0=s/p,u/p,a/p
PP=p**4
D=lambda y:y*(y-1)
CA=lambda y:D(y)*(y-a0)
Db=lambda y:a0*(y*y/2-y**3/3)/2
Pb=lambda y:(1+a0)*y**3/3-a0*y*y/2-y**4/4
B0,B1=g[0]*(-ct(1,24))/(1-p),g[1]*ct(1,96)/(1-s)
B=lambda y:B0*(y-s0)/(1-s0)+B1*(y-1)/(s0-1)
zeta=(B0*s0-B1)/(B0-B1)
zz=p*zeta
assert all(zz!=y for y in allY)
Pa=ct(27,10)
ds=[(1-y)*B(y/p)/gi for y,gi in zip(Y,g)]
ps=[2*d+Pa*(y/p-1)*B(y/p)/gi for y,gi,d in zip(Y,g,ds)]
assert ds[:2]==[-ct(1,24),ct(1,96)] and ps[:2]==[-ct(1,12),ct(1,192)]
assert ps[0]*ds[1]-ps[1]*ds[0]==-ct(1,1536)
assert g[2]*(-D(u0)**2/4)==Pa*(u0-1)*B(u0)
print("exact 11-node degree-eleven scalar rule; ten-to-eleven node change leaves one true monic nodal condition")
print("two actual independent old actions; physical common root zeta is distinct from all live nodes and from 1")

n=16
orig=[0,1,4,6]
si,ui=5,7
G=[ext([],n),ext([a0],n),ext([],n),ext([a0],n)]
G.append(ext([ct(-5),ct(6)],n))
def embed(v,where):
    z=[Z]*n
    for q,j in zip(v,where,strict=True):z[j]=q
    return z
G.append(embed([ct(1,24),ct(4,9),ct(1,72)], [0,1,4]))
G.append(embed([ct(20,3),-ct(86,9),-ct(1,9),ct(4)],[0,1,4,si]))
cs=[Z,a0,O,O]
dd=[Z,-a0*a0/2,O,-O]
M=[[y**j for y in cs]for j in range(3)]+[dd]
tags=[si,ui]
qU=(ds[2]-Db(u0))/(a0*D(s0)/2)
assert Pb(u0)+qU*CA(s0)==ps[2]
for i,y in enumerate(Y[2:],2):
    w=y/p
    if i==2:
        actu=[qU]; tag=[si]; seen=[s0]
    else:
        actu=rs([[a0*D(s0)/2,a0*D(u0)/2],[CA(s0),CA(u0)]],
                [ds[i]-Db(w),ps[i]-Pb(w)])
        tag=tags;seen=[s0,u0]
    qA=rs(M,[w**(j+1)/(j+1)-dot(actu,[v**j for v in seen])for j in range(3)]+[Z])
    G.append(embed(qA+actu,orig+tag))
assert len(G)==14
cal=[0,1,4,6,8,9]
DY=[Z,O,t/p,r/p]
pres=(0,4,8,9)
DX=[]
for j,b in enumerate(DY):
    P=nd(v for i,v in enumerate(DY)if i!=j)
    DX.append([v/ev(P,b)for v in P])
I1=[Z]*n
for k in range(4):
    e=J(DX[k],O/p)
    if k==1:I1[4]=I1[6]=e/2
    else:I1[pres[k]]=e
G.extend([I1,[Z]*n])
G=[[p*x for x in row]for row in G]
lb=[O,O,-O,-O,weights[0]/2,weights[1],weights[0]/2,*weights[2:],m[-1],m[0]]
assert len(G)==len(lb)==n
c=[sum(row,Z)for row in G]
assert c==[Z,a]*2+[p,s,p,*Y[2:],O,Z]
assert all(not any(row[i:])for i,row in enumerate(G))

# Two literal old folds, before transposition into the primal method.
mate=[15,10]
for j,row in enumerate(G[4:],4):
    for i,k in enumerate(mate):
        x=row[k]/lb[k]
        row[i]+=x
        row[i+2]-=x
for row in G:
    assert all(row[k]/lb[k]==row[i+2]/lb[i+2]for i,k in enumerate(mate))
assert all(not any(row[i:])for i,row in enumerate(G))
assert all(sum(row,Z)==c[i]for i,row in enumerate(G))
assert all(not any(row[-2:])for row in G)

poolidx=[(4,6),(5,),(7,),(8,),(9,),(10,),(11,),(12,),(13,)]
def pool(v):
    return [sum((v[j]for j in k),Z)/len(k)for k in poolidx]
W={"":([O]*n,O)}
from itertools import product
for j in range(1,4):
    for ar in product("LY",repeat=j):
        U="".join(ar)
        v,x=W[U[1:]]
        if U[0]=="L":
            vv=[dot(row,v)for row in G];xx=x/j
        else:
            vv=[a*b for a,b in zip(c,v)];xx=x
        W[U]=vv,xx
        assert pool(vv)==[xx*y**j for y in Y]
        assert vv[:2]==vv[2:4]
d0=[x-y*y/2 for x,y in zip(W["LY"][0],c)]
Cd=[x*y for x,y in zip(c,d0)]
assert d0[4]==p*p and d0[6]==-p*p
Dact=pool([dot(row,Cd)for row in G])
Pact=[x-y**4/4 for x,y in zip(pool([dot(row,[v**3 for v in c])for row in G]),Y)]
assert Dact==[v*PP for v in ds] and Pact==[v*PP for v in ps]
rank=[[x**j for x in c]for j in range(4)]+[d0,Cd]
assert len(cal)==6
rs([[row[k]for row in rank]for k in cal],[O]+[Z]*5)
print("literal old cubic rank six, individually cubic-clean s,u,t,r; rough p values cancel only in the actual half-mass pool")
print("all 9 actual pure/dirty action profiles exactly in R(Y−zeta)P1 with independent pair")

R=[O/v for v in g]
Qd=[prod(y-x for j,x in enumerate(Y)if i!=j)for i,y in enumerate(Y)]
M2=[[sum((y**(i+j)*R0/(y*d)for y,R0,d in zip(Y,R,Qd)),Z)for j in range(4)]for i in range(4)]
def high(A):
    W3=rs(M2,[A**i for i in range(4)])
    vals=[ev(W3,y)/(y*d)for y,d in zip(Y,Qd)]
    assert all(dot(vals,[y**i for y in Y])==Z for i in range(1,6))
    assert all(dot(vals,[s*y**i for s,y in zip(R,Y)])==A**i for i in range(4))
    return vals
v1,vz=high(O),high(zz)
assert v1[-1]*vz[-2]-v1[-2]*vz[-1]!=Z
print("two actual independent high dual normalization channels, also independent on the last two physical columns")

# Original forward/reverse attachment and four literal primal fusions.
F=[list(map(ct,r))for r in F0]; DF=[list(map(ct,r))for r in DF0]
raw=list(F); bw=[Z]*8
X=[1-y for y in c]
for i in range(n-1,-1,-1):
    js=list(range(n-1,i,-1))
    tail=[lb[j]*G[j][i]/lb[i]for j in js]
    head=[J(f,X[i])-dot(tail,[ev(f,X[j])for j in js])for f in zip(*DF)]
    raw.append(head+tail);bw.append(lb[i])
ix=lambda i:8+n-1-i
alias={ix(i+2):ix(k)for i,k in enumerate(mate)}
alias.update({ix(14):0,ix(15):7})
A=[];b=[];where={}
for i,row in enumerate(raw):
    assert len(row)==i
    u=[Z]*len(A)
    for j,x in enumerate(row):u[where[j]]+=x
    if i in alias:
        where[i]=where[alias[i]]
        assert u==ext(A[where[i]],len(u))
        b[where[i]]+=bw[i]
    else:
        assert all(u!=ext(r,len(u))for r in A)
        where[i]=len(A);A.append(u);b.append(bw[i])
assert len(A)==20
print("actual strict 24→20 primal folds, both signed-old and both physical endpoint rows")

@lru_cache(None)
def ph(t):
    return [O]*20 if not t else [prod(v)for v in zip(*(Ap(s)for s in t),strict=True)]
@lru_cache(None)
def Ap(t):return [dot(row,ph(t))for row in A]
@lru_cache(None)
def size(t):return 1+sum(size(s)for s in t)
@lru_cache(None)
def gamma(t):return size(t)*prod(gamma(s)for s in t)

def verify(Tmax=10):
    t=[()];s=0
    for i in range(1,Tmax+1):
        for w in t:assert dot(b,ph(w))*gamma(w)==O,(i,name(w))
        s+=len(t)
        t=sorted({u for v in t for u in attach(v)})
    assert s==1205 and len(t)==1842
    print("independent literal ordinary rooted lower census",s)
    for w in t:
        e=dot(b,ph(w))*gamma(w)-O
        if e!=Z:
            print("true order-eleven failure",name(w),"sign",sg(e))
            break
    else:raise RuntimeError("fixture exceeds claimed scope")

if __name__=="__main__":verify()
