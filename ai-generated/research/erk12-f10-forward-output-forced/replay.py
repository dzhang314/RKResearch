"""Two rooted ranks for the literal physical forward contrast argument."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import prod
from pathlib import Path
import json,os

P=Path(__file__).resolve().parent
R=Path(os.environ.get("RK_RESEARCH_DIR",str(P.parent)))
def get(name,filename,digest):
    b=(R/name/filename).read_bytes()
    assert sha256(b).hexdigest()==digest
    return json.loads(b)
old=get("erk11-fourteen-joint-positive-shifts","opening.json",
       "cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8")
nine=get("erk12-f9-two-independent-sixth-means","literal.json",
        "92b72bfeb31eb31a0376d543f5d0a65702dc560723d823b5481a62f542f43ab7")
ten=get("erk12-f10-four-contact-two-means","literal.json",
       "a648aceea23464e5e81a1e8073acefc176b378a4be4cc7fbd66eebf15ff08e16")
Z=Q(0);O=Q(1)
pad=lambda p,n:list(p)+[Z]*(n-len(p))
def ev(p,x):
    y=Z
    for a in reversed(p): y=y*x+a
    return y
def scale(a,z):return [z*x for x in a]
def add(a,b):return [x+y for x,y in zip(a,b,strict=True)]
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z)
def rank(A):
    M=[list(row)for row in A]; i=0
    for j in range(len(M[0])):
        k=next((k for k in range(i,len(M))if M[k][j]),None)
        if k is None:continue
        M[k],M[i]=M[i],M[k]
        for k in range(i+1,len(M)):
            if M[k][j]:M[k]=add(M[k],scale(M[i],-M[k][j]/M[i][j]))
        i+=1
        if i==len(M):break
    return i
def rat(p):
    n,d=[ev(list(map(Q,x)),Q(5,2))for x in p]
    assert d
    return n/d
A=[[Q(x)for x in row]for row in ten["A"]]
D10=[list(map(Q,row))for row in ten["D"]]
D9=[[Q(x)/2**j for x in row]for j,row in enumerate(nine["D"])]
D8=[[Q(5,2)**j*rat(x)for x in row]for j,row in enumerate(old["Pi"])]
assert A[:8]==[[Q(2,5)*rat(x)for x in row]for row in old["A"]]
assert A[:9]==[[2*Q(x)for x in row]for row in nine["A"]]
sigma,z=Q(2),Q(3,2)
for j,c in zip((0,7,8,9),(Z,O,sigma,z),strict=True):
    assert sum(A[j])==c
    assert [ev(p,c)for p in zip(*D10,strict=True)]==[Q(i==j)for i in range(10)]
@lru_cache(None)
def size(t):return 1+sum(size(s)for s in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(s)for s in t)
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in graft(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def G():
    T=[[],[()]]
    for n in range(2,8):T.append(sorted({u for t in T[-1]for u in graft(t)}))
    return T
def M():
    T=[[],[()]]
    def parts(L,w,j):
        if not w:yield ()
        for k in range(j,len(L)):
            t=L[k]
            if size(t)>w:break
            for u in parts(L,w-size(t),k):yield (t,)+u
    for n in range(2,8):
        T.append(list(parts([t for L in T for t in L],n-1,0)))
    return T
@lru_cache(None)
def phi(t,mode):
    sons=[phi(s,mode)for s in t]
    return [prod((dot(a,b[:i])*(size(s)if mode else O)for s,b in zip(t,sons,strict=True)),
                 start=O)for i,a in enumerate(A)]
def h(p,n,u):
    q=[-x for x in pad(p,7)]
    q[n-1]+=u
    return q
Pstar=pad([0, -4, 15, -16, 5],7)
# Pstar is derivative of X^2(X-1)^2(X-2).
assert ev(Pstar,sigma)==4
K3=[Z,Q(2),Q(-3),O]
def pmul(a,b):
    p=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return p
jp=pmul(pmul(K3,K3),[-z,O])
Qp=[jp[j]*j for j in range(1,8)]
assert ev(Qp,z)==Q(9,64)
for mode,T in [(False,M()),(True,G())]:
    assert [len(t)for t in T[1:]]==[1,1,2,4,9,20,48]
    H8=[];H9=[];H10=[];full=[];small=[]
    for n in range(1,8):
        for t in T[n]:
            if n==7 and any(size(s)>5 for s in t):continue
            y=phi(t,mode)
            u=O if mode else Q(n,density(t))
            f8=[dot(r,y[:8])for r in D8]
            f9=[dot(r,y[:9])for r in D9]
            f10=[dot(r,y)for r in D10]
            a=y[8]-ev(f8,sigma); b=y[9]-ev(f9,z)
            h8,h9,h10= [h(p,n,u)for p in (f8,f9,f10)]
            if n<=5:
                assert a==b==0 and not any(h10)
                small.append(y)
            else:
                assert a==ev(h8,sigma) and b==ev(h9,z)
                assert not any(ev(h10,c)for c in (Z,O,sigma,z))
                if n==6:H8.append(h8)
                H9.append(h9);H10.append(h10);full.append(h10+[a,b])
    assert rank(small)==8
    assert len(H8)==20 and len(H9)==len(H10)==len(full)==48
    assert rank(H8)==rank(H8+[Pstar])==3
    assert rank(H9)==rank(H9+[Qp])==4
    assert rank(H10)==3 and rank(full)==5
    print(("Leaf graft"if mode else"Root multiset")+": strict F10 contact outputs; ranks 8,3,4,3,5; actual two contrast directions")
