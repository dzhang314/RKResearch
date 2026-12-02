"""Independent direct H6 verification and exact stored-fibre all-tail veto."""
from high import *
from bound import aQ, contract, audit, guard, zero, one, Fraction
from physical import scalar, F8_SHA
from hashlib import sha256
from functools import lru_cache
from os import environ
import json

def check_H6():
    Q=Fraction
    th=Q(8,3)
    src=Path(environ.get('RK_RESEARCH_DIR',str(P.parent)))/'erk11-fourteen-joint-positive-shifts'/'opening.json'
    assert sha256(src.read_bytes()).hexdigest()==F8_SHA
    d=json.loads(src.read_text())
    def evr(p):
        return sum(Q(v)*th**i for i,v in enumerate(p))
    def read(s):return evr(s[0])/evr(s[1])
    F=[[read(a)/th for a in r]for r in d['A']]
    D=[[read(p)*th**i for p in r]for i,r in enumerate(d['Pi'])]
    @lru_cache(None)
    def size(t):return 1+sum(map(size,t))
    @lru_cache(None)
    def fact(t):return size(t)*prod(map(fact,t))
    @lru_cache(None)
    def at(t):
        if not t:return [Q(1)]*8
        return [prod(sum(x*y for x,y in zip(w,at(u)))for u in t)for w in F]
    def graft(t):
        G={tuple(sorted(t+((),)))}
        for i,u in enumerate(t):
            G.update(tuple(sorted(t[:i]+(v,)+t[i+1:]))for v in graft(u))
        return G
    pool=[()]
    for k in range(1,6):pool=sorted({r for t in pool for r in graft(t)})
    assert len(pool)==20
    H=[]
    for t in pool:
        q=[-dot(r,at(t),Q(0)) for r in D]+[Q(6,fact(t))]
        assert not ev(q,Q(0),Q(0)) and not ev(q,Q(1),Q(0))
        p=quo(q,[Q(0),Q(-1),Q(1)],Q,lambda x: assert_zero(x))
        for h in (p,):
            a,b,l,m=poles(th,Q)
            assert not l*ev(h,1-a,Q(0))-(-m)*ev(h,1-b,Q(0))
        H.append(p)
    for I in combinations(range(20),3):
        for J in combinations(range(4),3):
            try:
                solve([[H[i][j]for j in J]for i in I],[Q(0)]*3)
                print('all 20 original rational size-six sources lie in the exact two-contact kernel, rank exactly 3')
                return
            except ZeroDivisionError:pass
    raise RuntimeError('rank')

def assert_zero(a):assert not a,a

def check():
    check_H6()
    K=contract();_,mass,c=scalar(K)
    p0,p1,s0,s1=poles(Fraction(8,3),Fraction)
    assert p0==Fraction(1,5) and p1==Fraction(1,4)
    assert s0+s1!=0
    for j in (8,9):
        f=low_first(K,aQ,c,j)
        guard(f)
        print('alternative first cubic-tail label',j,'literal unpaid fifth',f.str(22))
    for j in (0,1):
        U,H,T,_=projective8(K,aQ,c,j)
        V=[row[0]*col[1]-row[1]*col[0]for row,col in combinations(U,2)]
        assert all(0 not in q for q in V)
        P8=nodal(T,aQ)
        for row,z in zip(H,U):
            p=interp(T,row,aQ)
            audit(p[7]-z[0])
            audit(p[6]-P8[7]*p[7]-z[1])
        print('actual first-eight choice',j,'three projective minors',*[q.str(22)for q in V])
        F,d=lift_high(K,aQ(8,3),aQ,c,(j,1-j),audit,guard)
        assert len(F)==6 and all(0 not in f for f,_ in F)
        print('fixed-horizon chronological original 3+2+1 gates',*[f.str(16)for f,_ in F])
    print('all six physical tail orders blocked at the fixed anchor, independent of guarded forward horizon')

if __name__=='__main__':check()
