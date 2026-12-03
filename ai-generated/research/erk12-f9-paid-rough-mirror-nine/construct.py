"""Exact physical 9+9+1 construction with a weighted noncontact mirror."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations,product
from math import prod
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
from kernel import K,Z,O,A0,D,hor,integ,rank,dot,mean,defect,sig,K3,gauss,multi,size,kbox,I
from build import pmul,pad

X=list(map(K,("1/12","1/6","1/4","1/3","5/12","1/2","2/3","5/6","11/12")))
xx=X[5:]
old_r=2
CF=[sum(row,Z)for row in A0]
r=CF[old_r]
assert r and r!=O and r!=sig and all(x not in CF for x in X)
site=[Z,O,sig,*X]
def jet(xs):
    z=[O]
    for x in xs:z=pmul(z,[-x,O])
    return z
def integral(f):return sum((x/(i+1)for i,x in enumerate(f)),Z)
def moments(f,word):
    for o in reversed(word):f=integ(f)if o=="B"else [Z]+f
    return integral(f)
L=[]
for i,x in enumerate(site):
    P=jet(site[:i]+site[i+1:])
    L.append(integral(P)/hor(P,x))
assert all(L)
la=L[3:]
assert all(dot(L,[x**j for x in site])==O/(j+1)for j in range(12))
lx=lambda n:[a*x**n for a,x in zip(la,X,strict=True)]
lam=lx(0)
G=[lx(i)[5:] for i in range(3)]
def d(a,b):return dot(list(a),list(b))
def rt(a,M):return [d(a,c)for c in zip(*M,strict=True)]
def scale(a,k):return [k*x for x in a]
def add(a,b,k=O):return [x+k*y for x,y in zip(a,b,strict=True)]
def solve(A,b):
    assert len(A)==len(b)
    m=len(A);n=len(A[0])
    assert rank(A)==m
    J=next(c for c in combinations(range(n),m)
           if rank([[row[j]for j in c]for row in A])==m)
    T=[[row[j]for j in J]for row in A]
    piv=[]
    def g(p):
        assert p
        piv.append(p)
    y=gauss(T,b,Z,g)
    z=[Z]*n
    for j,x in zip(J,y,strict=True):z[j]=x
    assert len(piv)==m and all(d(a,z)==v for a,v in zip(A,b,strict=True))
    return z,J
w0=list(map(K,(1,2,3,4)))
w0x=[a*x for a,x in zip(w0,xx,strict=True)]
J5=[g+[r**j]for j,g in enumerate(G)]+[w0+[Z],w0x+[Z]]
assert rank(J5)==5
H=[mean,defect]
F=[]
for h in H:
    F.append(solve(J5,[moments(h,w)for w in ("B","CB","CCB","BB","BCB")])[0])
SB=[(i,j)for i in range(4)for j in range(i)]
raw_r=add(G[1],G[0],-r)
eq=[]
tar=[]
for h,x in zip(H,F,strict=True):
    eq.extend(([w0[i]*x[j]for i,j in SB],
               [raw_r[i]*x[j]for i,j in SB]))
    tar.extend((moments(h,"BBB"),moments(h,"CBB")-r*moments(h,"BB")))
sol,J4=solve(eq,tar)
S=[[Z]*4 for _ in range(4)]
for (i,j),v in zip(SB,sol,strict=True):S[i][j]=v
nu_tail=add(w0,rt(G[0],S),-O)
w1=add(scale(w0,r),rt(raw_r,S))
w00=rt(w0,S)
G1=G[0]+[O]
GC=G[1]+[r]
GG=w0+[Z]
# Complete a true basis: H6, then K3 P3, then K3 P4.
H5=H[:]
for j in range(5):
    f=[Z]*j+K3
    if len(H5)<4 and j==4:raise AssertionError("rank loss in K3 P3")
    if rank([pad(y,8)for y in [*H5,f]])>len(H5):H5.append(f)
assert len(H5)==5 and all(len(f)<=7 for f in H5[:4])
for j,f in enumerate(H5[2:],2):
    if j<4:
        xt=solve([G1,GC,GG],[moments(f,w)for w in ("B","CB","BB")])[0]
    else:xt=solve([G1],[moments(f,"B")])[0]
    F.append(xt)
def ev(f):return [hor(f,x)for x in X]
DE=[ev(f)for f in H5]
F_tail=S+[nu_tail]
Afan=[]
for j,tail in enumerate(F_tail):
    b=[y[j]-d(f[5:],tail)for f,y in zip(DE,F,strict=True)]
    Afan.append(solve([f[:5]for f in DE],b)[0])
B=[[Z]*9 for _ in range(5)]+[a+b for a,b in zip(Afan[:4],S,strict=True)]
nu=Afan[4]+nu_tail
assert all(not B[i][j]for i in range(9)for j in range(i,9))
W=[add(rt(lx(j),B),scale(nu,r**j))for j in range(3)]
C=lambda f:[x*y for x,y in zip(f,X,strict=True)]
tests=[]
for g,ws,fs in ((0,"",H5),(1,"",H5[:4]),(0,"B",H5[:4]),
                (2,"",H),(1,"B",H),(0,"CB",H),(0,"BB",H)):
    h=W[g]
    for u in ws:h=rt(h,B)if u=="B"else C(h)
    name="C"*g+"B"+ws
    for f in fs:
        assert d(h,ev(f))==moments(f,name),(g,ws)
        tests.append((name,f))
assert len(tests)==21
assert any(d(nu,ev(f))for f in H)
Ecols=[ev(c)for c in zip(*D,strict=True)]
Jcols=[ev(integ(c))for c in zip(*D,strict=True)]
A=[row[:]for row in A0]+[
    [v[i]-d(B[i],w)for v,w in zip(Jcols,Ecols,strict=True)]+B[i][:i]
    for i in range(9)]
A.append([a+d(nu,w)for a,w in zip(pad(A0[old_r],9),Ecols,strict=True)]+scale(nu,-O))
b=[Z]*9+la+[-O]
b[0],b[7],b[8]=L[:3]
b[old_r]=O
assert [len(row)for row in A]==list(range(19))
assert [sum(row,Z)for row in A]==CF+X+[r]
assert all(pad(row,19)!=pad(prev,19) for i,row in enumerate(A)for prev in A[:i])
print("Exact scalar degree eleven; nineteen distinct strict rows; all 21 true word equations; mirror grade-seven contrast live")
print("Causal tail chosen via the live five-by-five and four-by-six systems,",J4)
