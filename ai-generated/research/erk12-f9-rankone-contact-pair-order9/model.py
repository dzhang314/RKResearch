"""Reconstruct the literal 19 raw stages and actual zero-mean high primitive."""
from pathlib import Path
import json,os,sys
from hashlib import sha256
from fractions import Fraction as Fq
from math import prod
from functools import lru_cache
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR", here.parent))
source=repo/"erk12-f9-three-contact-rank-one-means"
m=(source/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"head-manifest.sha256").read_text().strip()
for line in m.decode().splitlines():
    code,label=line.split()
    assert sha256((source/label).read_bytes()).hexdigest()==code
sys.path.insert(0,str(source))
from build import (A as AF,D,sig,hor,integ,pad,dot,pmul,K,Z,O,defect,mean,val,old,T as theta,rank)
from profiles import (graft,src,original,size,density)
from field import p

def solve(M,y,init=None):
    n=len(M[0]);U=[list(r)+[z]for r,z in zip(M,y,strict=True)];ps=[]
    for j in range(n):
        k=len(ps);i=next((i for i in range(k,len(U))if U[i][j]),None)
        if i is None:continue
        U[k],U[i]=U[i],U[k];z=U[k][j];U[k]=[v/z for v in U[k]]
        for l in range(k+1,len(U)):
            t=U[l][j]
            if t: U[l]=[v-t*w for v,w in zip(U[l],U[k],strict=True)]
        ps.append(j)
    if any(r[-1] for r in U[len(ps):]):raise ValueError(("inconsistent", len(ps),len(M),n))
    a=[Z]*n if init is None else init[:]
    for r,j in reversed(list(zip(U,ps))):a[j]=r[-1]-dot(r[:n],a)
    assert [dot(r,a)for r in M]==list(y)
    return a,ps
def pi(f,x=O):return hor(integ(f),x)
def poly(xs):
    v=[O]
    for x in xs:v=pmul(v,[-x,O])
    return v
def d(a,b):return sum((x*y for x,y in zip(a,b)),Z)
def e(i,n):return [O if j==i else Z for j in range(n)]

L=graft()
P4=[t for G in L[1:5]for t in G]
D8=[[theta**j*val(x)for x in row]for j,row in enumerate(old["Pi"])]
c0=[-hor(list(c),sig)for c in zip(*D8,strict=True)]+[O]
assert all(not dot(original(t),c0)for G in L[1:6]for t in G)
L6=[t for t in L[6]if all(size(u)<=4 for u in t)]
ell,_=solve([src(t,False)for t in L6],[dot(original(t),c0)for t in L6])
cf,_=solve([original(t)for t in P4+L[5]],
           [Z]*len(P4)+[dot(c0,original((u,)))-dot(ell,src((u,),False))for u in L[5]])
ell0=dot(ell,pad(defect,6))
assert ell0 and any(dot(cf,original(t))for t in L[5])
for t in L[6]:
    r=dot(cf,original(t[0])) if len(t)==1 else Z
    assert dot(c0,original(t))==dot(ell,src(t,False))+r
K3=poly([Z,O,sig])
p7=list(map(K,("1/12","1/6","1/4","5/12","1/2","2/3","5/6")))
G=pmul(K3,poly(p7));xs=p7+[pi([Z]+G)/pi(G)]
assert len({tuple(v.pack()) for v in xs})==8
N=poly([Z,O,sig]+xs)
nodes=[Z,O,sig]+xs
ww=[]
for i,x in enumerate(nodes):
    f=poly(nodes[:i]+nodes[i+1:]);ww.append(pi(f)/hor(f,x))
assert all(d(ww,[x**j for x in nodes])==O/(j+1) for j in range(12))
assert all(ww)
beta=K("1/13")
raw=[sig]+xs+[sig]
l=[beta]+ww[3:]+[-beta]
T=[O-r for r in raw]
a=[-1/ell0]+[Z]*8+[-1/ell0]
V0=[hor(defect,x)-a[i]*ell0 for i,x in enumerate(raw)]
V1=[hor(mean,x)-a[i]*dot(ell,pad(mean,6))for i,x in enumerate(raw)]
assert V0[0]==V0[9]==1
J0=[pi(defect,x)for x in raw]
P3=[pmul(K3,[Z]*i+[O])for i in range(4)]
EX=[[hor(f,x)for x in raw]for f in P3]
EX1=[hor(mean,x)for x in raw]
def pay(f,n,fac):
    return pi(pmul(poly([O]*n),f))*(-1)**n/fac
W0=[Z]+[l[i]*T[i]for i in range(1,9)]+[Z]
sh=[Z]+[1/(hor(K3,x)*prod((x-y for y in xs if y!=x),start=O))for x in xs]+[Z]
tau=W0[8]/(l[9]*sh[8])
Llast=[tau*v for v in sh]
assert all(not dot(Llast,u)for u in EX+[a,V0]) and J0[9]==0
assert Llast[8]*l[9]==W0[8]
late7=T[8]*(W0[7]-l[9]*Llast[7])+l[9]*T[9]*Llast[7]
W1rhs=[pay(f,2,2)for f in P3]+[Z,Z,l[9]*T[9]*Llast[8],late7]
W1,_=solve(EX+[a,e(9,10),e(8,10),e(7,10)],W1rhs)
assert W1[0]==W1[9]==0
R0=[p-l[9]*T[9]*q for p,q in zip(W1,Llast,strict=True)]
def build():
    B=[[Z]*10 for i in range(9)]+[list(Llast)]
    ij=[(i,j)for j in range(8)for i in range(j+1,9)]
    br=[];Y=[]
    for i in range(1,9):
        br.append([V0[q] if k==i else Z for k,q in ij]);Y.append(J0[i])
    for j in range(8):
        for g,w in ((l,W0),([u*t for u,t in zip(l,T,strict=True)],W1)):
            br.append([g[i] if j==q else Z for i,q in ij])
            Y.append(w[j]-g[9]*Llast[j])
    for g,s in (([u*t*t for u,t in zip(l,T,strict=True)],3),(W1,6),(Llast,None)):
        for x,p in ((EX1,mean),(a,None)):
            br.append([g[i]*x[j]for i,j in ij])
            sale=pay(p,3,s) if s is not None and p is not None else Z
            Y.append(sale-g[9]*dot(Llast,x))
    ans,ps=solve(br,Y)
    assert (len(ans),len(br),len(ps))==(36,30,27)
    for (i,j),v in zip(ij,ans,strict=True):B[i][j]=v
    assert [dot(r,V0)for r in B]==J0
    assert [d(l,[r[j]for r in B])for j in range(10)]==W0
    q=[dot(r,a)for r in B]
    assert q[1] and not q[9]
    return B,q

def assemble(B,ba,on=True):
    AA=list(map(list,AF))
    for i,x in enumerate(raw):
        out=[pi(list(f),x)-sum(B[i][k]*hor(list(f),raw[k])for k in range(i))+
             (a[i]*cf[j]-ba[i]*c0[j]if on else Z)for j,f in enumerate(zip(*D,strict=True))]
        AA.append(out+B[i][:i]);assert sum(AA[-1])==x
    b=[Z]*9+l
    b[0],b[7],b[8]=ww[:3]
    assert [len(r)for r in AA]==list(range(19))
    if on:assert all(pad(AA[j],i)!=AA[i]for i in range(19)for j in range(i))
    return AA,b

from guards import interval,boxes
theta_lo,theta_hi=boxes[1]
def hp(a):
    return sum(Fq(str(q))*a**j for j,q in enumerate(p.coeffs()))
assert hp(theta_lo)*hp(theta_hi)<0
for i in range(255):
    middle=(theta_lo+theta_hi)/2
    if hp(theta_lo)*hp(middle)>0:
        theta_lo=middle
    else:
        theta_hi=middle


def enclose(q):
    return interval(q,theta_lo,theta_hi)


def within(q, a, b):
    l,u=enclose(q)
    return Fq(a)<l<=u<Fq(b)


def verify_coeffs():
    B,Ba=build()
    A,out=assemble(B,Ba)
    assert within(ell0,"-.021","-.020")
    assert within(xs[-1],".9453",".9454")
    assert all(within(y,"0","1")for y in xs)
    assert all(all(v!=u for u in (Z,sig,O))for v in xs)
    assert all(enclose(v)[0]>Fq(".04") or enclose(v)[1]<-Fq(".04") for v in l)
    assert within(Ba[1],".01482",".01484")
    for row in (*B,):
        assert len(row)==10
    assert all(dot(B[i],V0)==J0[i]for i in range(10))
    assert all(hor(defect,x)==0 for x in (Z,sig,O))
    assert all(pi(defect,x)==0 for x in (Z,sig,O))
    Ex=(W0,W1,R0)
    assert all(dot(q,a)==0 for q in Ex)
    K1=[[hor(f,y)for y in raw]for f in P3]
    assert all(dot(W1,x)==pay(f,2,2)==dot(R0,x)for f,x in zip(P3,K1,strict=True))
    def times(row):
        return [d(row,[q[i]for q in B])for i in range(10)]
    W2=times([v*t*t for v,t in zip(l,T,strict=True)])
    Y1=times(W1);Y2=times([v*t for v,t in zip(W0,T,strict=True)]);Y3=times(R0)
    assert all(dot(w,a)==0 for w in (W2,Y1,Y2,Y3))
    for f in (defect,mean):
        x=[hor(f,u)for u in raw]
        assert all(dot(w,x)==pay(f,3,j)for w,j in ((W2,3),(Y1,6),(Y2,3),(Y3,6)))
    J={"A":[[x.pack()for x in r]for r in A],"weights":[q.pack()for q in out]}
    data=(json.dumps(J,sort_keys=True,separators=(",",":"))+"\n").encode()
    return data,A,out,B,Ba


if __name__=="__main__":
    data,A,b,B,Ba=verify_coeffs()
    digest=sha256(data).hexdigest()
    if sys.argv[1:]==["--digest"]:
        print(digest)
    elif sys.argv[1:]==["--emit"]:
        sys.stdout.buffer.write(data)
    else:
        assert sys.argv[1:]==[]
        assert (here/"literal.sha256").read_text().strip()==digest
        print("literal strict nineteen actual stages from rank-27 causal solve")
        print("true on-contact sigma copies opposite 1/13; scalar degrees 0..11")
        print("all ten original paid mean-zero h0 primitives; early Ba lies in (.01482,.01484)")
        print("thirty actual linear gates and literal true word moments independently substituted")
