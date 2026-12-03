"""Exact two-mirror 9+8+2 construction with true cubic shape checks."""
from pathlib import Path
from hashlib import sha256
import os,sys
from itertools import combinations
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-paid-rough-mirror-nine"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="638275797f828f143cfd07640f54b5c82f7b56c85cb8c13870bff93a744c6a3a"
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,f=line.split()
    assert sha256((base/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from construct import (K,Z,O,A0,D,CF,mean,defect,sig,K3,rank,hor,integ,moments,
                       integral,jet,pad,solve,rt,d,add,scale,kbox,I,multi,size)
from kernel import f_norm
from build import pmul

old=(2,3)
r,s=(CF[j]for j in old)
assert r!=s and all(a and a!=O and a!=sig for a in (r,s))
third=multi(3)[3]
D3=[[3*d(A0[j],f_norm(t)[:j])-CF[j]**3 for j in old]for t in third]
assert len(D3)==2 and D3[0]==[Z,Z] and all(D3[1])
del1,del2=D3[1]
assert del1*(1-s)!=del2*(1-r)
assert del1*del2*(s-r)
print("Live distinct rough clocks; genuine cubic defect rank one and distinct-clock marked rank two")
X=list(map(K,("1/12","1/6","1/4","5/12","1/2","2/3","5/6")))
N0=pmul(K3,jet(X))
den=integral(N0);assert den
xlast=integral([Z]+N0)/den
X.append(xlast)
assert not integral(pmul(N0,[-xlast,O]))
assert all(a not in CF for a in X)and rank([[x**j for x in X]for j in range(8)])==8
site=[Z,O,sig,*X]
L=[]
for i,x in enumerate(site):
    f=jet(site[:i]+site[i+1:])
    L.append(integral(f)/hor(f,x))
assert all(L) and all(d(L,[x**j for x in site])==O/(j+1)for j in range(12))
la=L[3:]
def ev(f):return [hor(f,x)for x in X]
def lx(j):return [v*x**j for v,x in zip(la,X,strict=True)]
G=[lx(j)[5:]for j in range(3)]
xx=X[5:]
w0=list(map(K,(1,2,3)))
w0x=[u*x for u,x in zip(w0,xx,strict=True)]
J5=[row+[r**j,s**j]for j,row in enumerate(G)]+[w0+[Z,Z],w0x+[Z,Z]]
assert rank(J5)==5
H=[mean,defect]
F=[solve(J5,[moments(h,w)for w in ("B","CB","CCB","BB","BCB")])[0]for h in H]
assert rank([f[3:]for f in F])==2
w1,Jw=solve([f[:3]for f in F],[moments(h,"CBB")for h in H])
PS=[(i,j)for i in range(3)for j in range(i)]
Sv,Js=solve([[w0[i]*f[j]for i,j in PS]for f in F],[moments(h,"BBB")for h in H])
S=[[Z]*3 for _ in range(3)]
for (i,j),x in zip(PS,Sv,strict=True):S[i][j]=x
N0=add(w0,rt(G[0],S),-O)
N1=add(w1,rt(G[1],S),-O)
mu2=scale(add(N1,N0,-r),1/(s-r))
mu1=add(N0,mu2,-O)
assert add(rt(G[0],S),add(mu1,mu2))==w0
assert add(rt(G[1],S),add(scale(mu1,r),scale(mu2,s)))==w1
H5=H[:]
for j in range(5):
    f=[Z]*j+K3
    if rank([pad(y,8)for y in [*H5,f]])>len(H5):H5.append(f)
assert len(H5)==5 and all(len(f)<=7 for f in H5[:4])
for i,f in enumerate(H5[2:],2):
    if i<4:F.append(solve([G[0]+[O,O],G[1]+[r,s],w0+[Z,Z]],
                           [moments(f,w)for w in ("B","CB","BB")])[0])
    else:F.append(solve([G[0]+[O,O]],[moments(f,"B")])[0])
E5=list(map(ev,H5))
G5=S+[mu1,mu2]
fan=[solve([f[:5]for f in E5],[y[i]-d(f[5:],G5[i])for y,f in zip(F,E5,strict=True)])[0]
     for i in range(5)]
B=[[Z]*8 for _ in range(5)]+[a+b for a,b in zip(fan[:3],S,strict=True)]
Nus=[fan[3]+mu1,fan[4]+mu2]
assert rank(Nus)==2
V=[add(rt(lx(j),B),add(scale(Nus[0],r**j),scale(Nus[1],s**j)))for j in range(3)]
count=0
for j,w,inputs in ((0,"",H5),(1,"",H5[:4]),(0,"B",H5[:4]),(2,"",H),
                   (1,"B",H),(0,"CB",H),(0,"BB",H)):
    a=V[j]
    for x in w:a=rt(a,B)if x=="B"else [u*v for u,v in zip(a,X,strict=True)]
    for f in inputs:
        assert d(a,ev(f))==moments(f,"C"*j+"B"+w)
        count+=1
assert count==21
Ecols=[ev(q)for q in zip(*D,strict=True)]
Jcols=[ev(integ(q))for q in zip(*D,strict=True)]
A=[row[:]for row in A0]+[
    [u[i]-d(row,v)for u,v in zip(Jcols,Ecols,strict=True)]+row[:i]
    for i,row in enumerate(B)]
for j,nu in zip(old,Nus,strict=True):
    A.append([u+d(nu,v)for u,v in zip(pad(A0[j],9),Ecols,strict=True)]+scale(nu,-O)+[Z]*(len(A)-17))
b=[Z]*9+la+[-O,-O]
b[0],b[7],b[8]=L[:3]
for j in old:b[j]=O
assert [len(row)for row in A]==list(range(19))
assert [sum(row,Z)for row in A]==CF+X+[r,s]
assert all(pad(row,19)!=pad(prev,19)for i,row in enumerate(A)for prev in A[:i])
assert all(all(not x for x in row[i:])for i,row in enumerate(B))
assert all(any(d(nu,ev(f))for f in H)for nu in Nus)
print("Exact 11-site degree-eleven quadrature, 19 distinct strict rows, 21 original word equations")
print("Independent two-mirror grade-seven actuators; live tail solve minors",Jw,Js)
