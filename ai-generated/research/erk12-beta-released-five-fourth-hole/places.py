"""Exact split-prime corroboration of the independently defined real scalar circuit."""
from scalar import *
from flint import nmod_poly
from fractions import Fraction as RQ
from itertools import permutations
from functools import lru_cache
class Fp:
    p=None
    __slots__=('v',)
    def __init__(a,v=0):
        if isinstance(v,Fp):a.v=v.v;return
        if isinstance(v,int):a.v=v%Fp.p;return
        q=RQ(str(v));a.v=(q.numerator*pow(q.denominator,-1,Fp.p))%Fp.p
    def __bool__(a):return bool(a.v)
    def __eq__(a,b):return a.v==Fp(b).v
    def __add__(a,b):return Fp(a.v+Fp(b).v)
    __radd__=__add__
    def __neg__(a):return Fp(-a.v)
    def __sub__(a,b):return Fp(a.v-Fp(b).v)
    def __rsub__(a,b):return Fp(Fp(b).v-a.v)
    def __mul__(a,b):return Fp(a.v*Fp(b).v)
    __rmul__=__mul__
    def __truediv__(a,b):return Fp(a.v*pow(Fp(b).v,-1,Fp.p))
    def __rtruediv__(a,b):return Fp(b)/a
    def __pow__(a,n):return Fp(pow(a.v,n,Fp.p))
    def __str__(a):return str(a.v)

def search(d,limit=3):
    m=[RQ(str(v))for v in d['m']]
    fields=['x','y','C4','P5','N','R5','L3','K','p0','by','bE','q0']
    R=lambda v:[RQ(str(F(v).a[j]))for j in range(12)]
    shape0={k:[R(v)for v in d[k]]if isinstance(d[k],list)else R(d[k]) for k in fields}
    def check(P):
        Fp.p=P
        vf=lambda q: Fp(q).v
        g=nmod_poly(list(map(vf,m)),P)
        if len(g.roots())<1:return
        Ev0={k:[[vf(x)for x in q]for q in shape0[k]]if isinstance(d[k],list)else [vf(x)for x in shape0[k]]
            for k in fields}
        def ev(q,r):
            a=0
            for c in q[::-1]:a=(a*r+c)%P
            return a
        for xr,md in g.roots():
            xr=int(xr)
            C4=[ev(q,xr)for q in Ev0['C4']]
            e0=nmod_poly(C4,P).roots()
            if len(e0)!=4:continue
            P5=[ev(q,xr)for q in Ev0['P5']]
            t0=nmod_poly(P5,P).roots()
            if len(t0)!=5:continue
            er=[int(q)for q,k in e0]
            tr=[int(q)for q,k in t0]
            yr=ev(Ev0['y'],xr)
            all0=er+tr+[xr,yr,0,vf(E),1]
            if len(set(all0))!=len(all0):continue
            mod={k:[Fp(ev(q,xr))for q in Ev0[k]]if isinstance(d[k],list)else Fp(ev(Ev0[k],xr))
                 for k in fields}
            return mod,list(map(Fp,er)),list(map(Fp,tr)),xr
    cnt=0
    for p in s.primerange(2000,1600000):
        try:d0=check(p)
        except ValueError:continue
        if d0:
            print('Split place',p,'x',d0[-1], 'early',*[str(x)for x in d0[1]],'tail',*[str(x)for x in d0[2]],flush=True)
            yield p,d0
            cnt+=1
            if cnt>=limit:return
if __name__=='__main__':
    for _ in search(scalar()):pass
