"""Literal truthful full-rank-eight forward half, scaled to the actual fold."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from flint import fmpq_mat
from after3_util import dot,ev
Z,O=F(0),F(1)

@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def density(t):return size(t)*prod(map(density,t))
@lru_cache(None)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted(t+((),)))]+[
        tuple(sorted(t[:i]+(q,)+t[i+1:]))for i,w in enumerate(t)for q in graft(w)])
def gather(n):
    T={()}
    for k in range(1,n+1):
        yield T
        T={s for t in T for s in graft(t)}
def parts(n):
    pool=[]
    for k in range(1,n+1):
        def recurse(i,n,pre):
            if n==0:yield pre
            else:
                for j in range(i,len(pool)):
                    r=pool[j]; s=size(r)
                    if s>n:break
                    yield from recurse(j,n-s,pre+(r,))
        nexts={tuple(sorted(t))for t in recurse(0,k-1,())}
        yield nexts
        pool+=sorted(nexts)
def M(X):return fmpq_mat([[str(a)for a in r]for r in X])
def forward(r=F(2,3)):
    # Published exact true full-rank example in erk-dense-five-one-label-complete.
    raw=[[], ['2/5'], ['3/20','1/20'], ['-1/5','-1/5','4/5'],
         ['6/5','3/5','-8/5','1/5'], ['-9/20','-3/4','6/5','3/10','3/10'],
         ['-16/85','-52/85','72/85','-12/85','36/85','8/17'],
         ['19/144','-5/48','-5/72','5/6','5/48','-35/72','85/144']]
    A=[[r*F(x)for x in p]for p in raw]
    c=[sum(row,Z)for row in A]
    d=[dot(row,c,Z)-y**2/2 for row,y in zip(A,c)]
    f=[dot(row,d,Z)for row in A]
    U=M([[y**j for j in range(5)]+[v,w,y*w]for y,v,w in zip(c,d,f)])
    assert U.det()
    V=U.inv()
    D=[[F(str(V[j,i]))for i in range(8)]for j in range(5)]
    assert [ev(col,Z,Z)for col in zip(*D)]==[O]+[Z]*7
    assert [ev(col,r,Z)for col in zip(*D)]==[Z]*7+[O]
    assert [sum((a*r**(j+1)/(j+1)for j,a in enumerate(col)),Z)for col in zip(*D)]==A[-1]+[Z]
    @lru_cache(None)
    def Fv(t):
        v=[O]*8
        for s in t:
            p=Fv(s)
            v=[x*dot(row,p,Z)for row,x in zip(A,v)]
        return v
    E=[];n0=0;n1=0
    for n,tset in enumerate(gather(7),1):
        for t in tset:
            if any(size(x)>5 for x in t):continue
            V=[dot(a,Fv(t),Z)for a in D]
            y=[Z]*n
            y[-1]=F(n,density(t))
            if n<=5:
                assert V==y+[Z]*(5-n);n0+=1
            else:
                H=[a-b for a,b in zip(y,V+[Z]*(n-5))]
                assert ev(H,Z,Z)==ev(H,r,Z)==0
                E.append(H+[Z]*(7-n))
                n1+=1
        if n==6:assert len(E)==20 and M(E).rank()==4
    assert n0==17 and n1==48 and M(E).rank()==5
    print('Literal forward row at 2/3, all 17 true decoder checks; actual H6 and cumulative H7 ranks 4 and 5')
    return A,D
if __name__=='__main__':forward()
