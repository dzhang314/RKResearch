"""Independent leaf graft of all actual rooted shapes through 11 on the literal rows."""
from flint import arb,fmpq,ctx
from math import prod
from functools import cache
from entrance import run
ctx.dps=85
def scalar(x):
    f=lambda p:fmpq(p.numerator,p.denominator)
    a=arb(f((x.l+x.u)/2),f((x.u-x.l)/2))
    assert all(a.contains(f(q))for q in (x.l,x.u))
    return a
@cache
def graft(t):
    return {tuple(sorted((*t,())))}|{tuple(sorted((*t[:i],w,*t[i+1:])))for i,s in enumerate(t)for w in graft(s)}
def audit():
    A,b,_=run()
    A=[[scalar(v)for v in row[:i]]for i,row in enumerate(A)]
    b=list(map(scalar,b))
    curr={()};vals={};ct=[];bad=0
    for k in range(1,12):
        ct.append(len(curr))
        for t in curr:
            V=[vals[v]for v in t]
            m=1+sum(x[0]for x in V)
            r=m*prod(x[1]for x in V)
            assert m==k
            w=[prod(x[2][i]for x in V)for i in range(20)]
            e=sum(x*y for x,y in zip(b,w,strict=True))-fmpq(1,r)
            if k<=10:
                assert e.contains(0),(k,t,e)
                vals[t]=(m,r,[sum(x*y for x,y in zip(row,w))for row in A])
            elif not e.contains(0):bad+=1
        if k<11:curr={s for t in curr for s in graft(t)}
    assert ct==[1,1,2,4,9,20,48,115,286,719,1842]
    assert bad
    print('independent leaf-graft rooted audit: 1205 lower enclosures include exact targets')
    print('actual size-11 separated failures:',bad,'of',ct[-1])
    print('corroboration only: lower exact equality is proved by genuine source identities')
if __name__=='__main__':audit()
