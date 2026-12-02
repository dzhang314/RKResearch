"""Independent exact rooted forward source exhaustion at the rational anchor."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from os import environ
from functools import lru_cache
from math import prod
import json
src=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))/'erk11-fourteen-joint-positive-shifts'/'opening.json'
assert sha256(src.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
th=Q(8,3)
data=json.loads(src.read_text())
def e(p):
    return sum((Q(v)*th**i for i,v in enumerate(p)),Q(0))
def read(p):
    return e(p[0])/e(p[1])
A=[[read(v)/th for v in r]for r in data['A']]
D=[[read(v)*th**j for v in r]for j,r in enumerate(data['Pi'])]
assert len(A)==8 and all(len(r)==i for i,r in enumerate(A))
assert len(D)==5 and all(len(r)==8 for r in D)
assert D[0]==[1]+[0]*7 and list(map(sum,zip(*D)))==[0]*7+[1]
assert [sum(a/Q(i+1)for i,a in enumerate(p))for p in zip(*D)]==A[-1]+[0]
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def den(t):return size(t)*prod(map(den,t))
@lru_cache(None)
def wd(t):
    if not t:return [Q(1)]*8
    return [prod(sum(a*b for a,b in zip(r,wd(u))) for u in t)for r in A]
def decode(t):
    return [sum(a*b for a,b in zip(r,wd(t)))for r in D]
def source(t):
    n=size(t)
    f=[-v for v in decode(t)]+[Q(0)]*(n-5)
    f[-1]=Q(n,den(t))
    p=[Q(0)]*(n-2)
    for j in range(n-1,1,-1):
        q=p[j-2]=f[j]
        f[j]=Q(0)
        f[j-1]+=q
    assert not any(f)
    return p
def rank(rows,d):
    R=[[Q(v) for v in r]+[Q(0)]*(d-len(r)) for r in rows]
    k=0
    for j in range(d):
        i=next((i for i in range(k,len(R))if R[i][j]),None)
        if i is None:continue
        R[k],R[i]=R[i],R[k]
        v=R[k]
        for i in range(k+1,len(R)):
            w=R[i]
            a=w[j]/v[j]
            R[i]=[x-a*y for x,y in zip(w,v)]
        k+=1
    return k
P=[]
counts=[1,1,2,4,9,20,48]
for n in range(1,8):
    def parts(i,g,R):
        if g==0:
            yield R
            return
        for k in range(i,len(P)):
            t=P[k];m=size(t)
            if m>g:break
            yield from parts(k,g-m,R+(t,))
    T=list(parts(0,n-1,()))
    assert len(T)==len(set(T))==counts[n-1]
    if n<=5:
        for t in T:assert decode(t)==[Q(n,den(t)) if j==n-1 else Q(0) for j in range(5)]
    if n==6:S=[source(t)for t in T]
    if n==7:
        T7=[t for t in T if all(size(u)<=5 for u in t)]
        assert len(T7)==28
        assert rank(S,5)==3
        S.extend(source(t)for t in T7)
        assert rank(S,5)==5
    P.extend(T)
for n in (8,9,10):
    t=((),)*(n-1)
    s=source(t)
    assert len(s)==n-2 and s[-1]==1
    S.append(s)
    assert rank(S,n-2)==n-2
print('independent true rooted F8 at 8/3: 17 exact low children, 20 size-six and 28 eligible size-seven sources')
print('source ranks 3 then 5; genuine larger bushes give 6,7,8 (size 8,9,10)')
for j in range(2,6):
    V=[[int(a+b==9)for a in range(10)]for b in range(10-j)]
    assert rank(V,10)==10-j and all(not any(row[:j])for row in V)
print('ten-site leading pairing gives exact dimension j for each forced j=2..5 cofactor cutoff')
