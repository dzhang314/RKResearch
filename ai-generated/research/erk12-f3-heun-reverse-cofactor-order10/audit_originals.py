#!/usr/bin/env python3
"""Assemble all 19 physical rows and numerically audit the original trees."""
from pathlib import Path
from functools import lru_cache
import contextlib, io, runpy
with contextlib.redirect_stdout(io.StringIO()):
    exact=runpy.run_path(str(Path(__file__).with_name("replay.py")))
globals().update({k:v for k,v in exact.items() if not k.startswith("__")})
mp.mp.dps=120
mp0=mp.mpf(0)
mid=lambda u:mp.mpf(u.mid)
T=[mid(v)for v in newT]
lam=[mid(v)for v in la]
nu=[mid(w)*mid(v)for w,v in zip(la,rho)]
B=[[mid(v)for v in row]for row in BI]
a=T[0]
dot=lambda u,v:mp.fsum(x*y for x,y in zip(u,v))
def D(t):
    x=1-t
    return [1-x,3*x*(1-x),3*x*x-2*x]
def ID(t):
    x=1-t
    return [x-x*x/2,3*x*x/2-x**3,x**3-x*x]
A=[[mp0]*19 for _ in range(19)]
A[1][0]=mp.mpf(1)
A[2][:2]=[mp.mpf(1)/2,mp.mpf(1)/2]
ids=list(range(3,17))+[18]
for i,k in enumerate(ids):
    A[k][:3]=[w-dot(B[i],[D(t)[j]for t in T])for j,w in enumerate(ID(T[i]))]
    for j in range(i):A[k][ids[j]]=B[i][j]
A[17][:3]=[w+dot(nu,[D(t)[j]for t in T])for j,w in enumerate(ID(a))]
for j in range(14):A[17][ids[j]]=-nu[j]
A[18][17]=-a/lam[-1]
A[18][ids[0]]-=A[18][17]
score=[mp.mpf(1)/42,mp0,mp0,mp.mpf(1)]+lam[1:-1]+[mp.mpf(-1),lam[-1]]
@lru_cache(None)
def profile(t):
    v=[mp.mpf(1)]*19
    for c in t:
        u=profile(c)
        v=[x*n(c)*dot(row[:i],u[:i])for i,(row,x)in enumerate(zip(A,v))]
    return tuple(v)
total=0
for k in range(1,12):
    res=[(t,dot(score,profile(t))-mp.mpf(1)/k)for t in trees(k)]
    maxr=max(abs(v)for t,v in res)
    if k<=10:
        assert maxr<mp.mpf("1e-20"),(k,mp.nstr(maxr,10))
        total+=len(res)
    else:
        t,r=next((t,r)for t,r in res if abs(r)>mp.mpf("1e-12"))
        assert t==((),(),(),(),((),(),(),(),()))
        assert mp.mpf("-0.0015520")<r<mp.mpf("-0.0015519")
    print("Original numeric audit",k,len(res),mp.nstr(maxr,9),flush=True)
assert total==1205
