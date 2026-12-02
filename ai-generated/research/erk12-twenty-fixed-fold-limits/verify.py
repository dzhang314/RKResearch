"""Certified real final-tableau equal-clock distinctions and two true rank frames."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
from itertools import combinations, product
from math import prod
from runpy import run_path
import os,sys
R=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
P=R/'erk12-f9-offmesh-interleaved-repeat-twelve'
assert sha256((P/'MANIFEST.sha256').read_bytes()).hexdigest()=='dbf63353acd9a9101f0c666e6408ea8ab0495a163ff77ebfbd8e8bd7a51d8fb6'
for line in (P/'MANIFEST.sha256').read_text().splitlines():
    h,f=line.split('  ')
    assert sha256((P/f).read_bytes()).hexdigest()==h,f
sys.path.insert(0,str(P))
from literal import actual,eq
from physical import physical,FWD
from trees import part_levels,name,size,den
from arbnum import Ball as B
from flint import arb,fmpq
D=actual(verbose=False)
A,b=physical(D,check=False)
C=[sum(row,B(0))for row in A];T=D['T']
OO=B(1);ZZ=B(0)
front=run_path(str(FWD))
fA,_,_=front['front']()
raw=(12,11,10,9,8,7,6,4,3,2,0)
# Classify exact clock groups using expressions, not interval coincidence.
FC=[sum(a,Q(0))/2 for a in fA]
F0=[('f',x)for x in FC]
SR={12:8,11:7,10:6,9:5,8:4,7:3,6:2,4:2,3:1,2:0,0:5}
lab=F0+[('s',SR[j])for j in raw]
for i,x in enumerate(FC):eq(C[i],B(x))
for i,j in enumerate(raw,9):eq(C[i],1-T[SR[j]])
grp={}
for i,x in enumerate(lab):grp.setdefault(x,[]).append(i)
gp=list(grp.values())
for gl,gr in combinations(gp,2):assert abs(C[gl[0]]-C[gr[0]])>B(Q(69,10000))
gg=[tuple(ii+1 for ii in g)for g in gp if len(g)>1]
assert gg==[(2,4),(5,7,8),(6,9),(13,20),(16,17)],gg
print('Exact nonsingleton primal clock groups:',gg)
q=lambda i:arb(i)
rawa=[[x.v for x in a]for a in A];bars=[x.v for x in b];clocks=[x.v for x in C]
Z,O=arb(0),arb(1)
@lru_cache(None)
def v(t):
    return [prod((sum((a*x for a,x in zip(row,v(u))),Z)for u in t),start=O)for row in rawa]
leaves=[(i,j)for g in gp for i,j in combinations(g,2)]
pairs={}
for n,L in enumerate(part_levels(11),1):
    for t in L:
        U=v(t)
        for i,j in leaves:
            if (i,j) not in pairs and 0 not in U[j]-U[i]:
                pairs[i,j]=(n,t,U[j]-U[i])
    if len(pairs)==len(leaves):break
assert len(pairs)==len(leaves)
for i,j in leaves:
    n,t,z=pairs[i,j]
    assert n<=11 and abs(z)>arb('1e-14'),(i,j,n,t,z)
    if j<9:
        assert front['phi'](t)[j]-front['phi'](t)[i]!=0
        for m in range(1,n):
            assert all(front['phi'](u)[j]==front['phi'](u)[i]for u in front['levels'][m])
    print('Actual pair',i+1,j+1,'separates at size',n,name(t),'with sign',1 if z>0 else -1)
dead=[i for i,x in enumerate(b)if x.v.is_zero()]
assert dead==list(range(1,8)),dead
def route(i):
    if i not in dead:return [i]
    for j in range(i+1,len(A)):
        if j<len(A)and i<len(A[j])and bool(A[j][i]):
            pt=route(j)
            if pt:return [i]+pt
    return None
for i in dead:
    P=route(i)
    assert P is not None and len(P)>1
    assert all(abs(A[j][k])>B(Q(1,10**10))for k,j in zip(P,P[1:]))
    assert abs(b[P[-1]])>B(Q(1,10**10))
    print('Zero-output literal stage',i+1,'has nonzero physical path',tuple(k+1 for k in P))
# Actual pair of finite interval elimination frames. An uncertain zero pivot
# is simply skipped; nonzero output rank is deduced only from live pivots.
class Span:
    def __init__(self):self.rows=[];self.k=[];self.data=[]
    def add(self,x,info):
        x=list(x)
        for p,r in zip(self.k,self.rows,strict=True):
            z=x[p]
            # Earlier elimination zeros are algebraic by construction. Avoid
            # expanding intervals after reusing them as literal zero.
            x=[xx-z*rr for xx,rr in zip(x,r,strict=True)]
            x[p]=Z
        live=[(float(abs(y)),i)for i,y in enumerate(x)if i not in self.k and 0 not in y]
        if not live:return False
        i=max(live)[1]
        d=x[i]
        x=[y/d for y in x];x[i]=O
        self.k.append(i);self.rows.append(x);self.data.append(info)
        return True
V=Span()
for n,L in enumerate(part_levels(11),1):
    for t in L:
        V.add(v(t),n)
        if len(V.k)==20:break
    if len(V.k)==20:break
assert len(V.k)==20
print('True profile full rank 20 with grades of accepted pivots:',V.data)
Ospan=Span()
@lru_cache(None)
def rw(w):
    if not w:return bars
    a=rw(w[:-1])
    if w[-1]=='C':return [x*y for x,y in zip(a,clocks,strict=True)]
    return [sum((a[j]*rawa[j][i]for j in range(i+1,20)),Z)for i in range(20)]
for n in range(12):
    for w in product('CA',repeat=n):
        Ospan.add(rw(w),n)
        if len(Ospan.k)==20:break
    if len(Ospan.k)==20:break
assert len(Ospan.k)==20
print('True rooted-context row full rank 20 with lengths of accepted pivots:',Ospan.data)
print('These ranks are separate flags, not a joint grade-12 Hankel lower bound.')
