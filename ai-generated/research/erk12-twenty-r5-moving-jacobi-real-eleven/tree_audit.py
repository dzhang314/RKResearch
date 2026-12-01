"""Independent leaf-graft interval audit of all original shapes on the literal array."""
from flint import arb,fmpq,ctx
from math import prod
from literal import stage_check
ctx.dps=90

def fr(x):
    return fmpq(x.numerator,x.denominator)
def convert(x):
    a=arb(fr((x.l+x.u)/2),fr((x.u-x.l)/2))
    assert a.contains(fr(x.l)) and a.contains(fr(x.u))
    return a
def graft(t):
    yield tuple(sorted((*t,())))
    for j,v in enumerate(t):
        for w in graft(v):
            yield tuple(sorted((*t[:j],w,*t[j+1:])))
def audit():
    A,b,c=stage_check()
    b=list(map(convert,b))
    A=[[convert(q)for q in row[:i]]for i,row in enumerate(A)]
    assert len(A)==len(b)==20
    curr={()};vals={};counts=[];bad12=0;loose=0
    for k in range(1,13):
        counts.append(len(curr))
        for t in curr:
            vs=[vals[u]for u in t]
            size=1+sum(v[0]for v in vs)
            fact=size*prod(v[1]for v in vs)
            assert size==k
            phi=[prod(w[2][i]for w in vs)for i in range(20)]
            d=sum(z*v for z,v in zip(b,phi,strict=True))-fmpq(1,fact)
            if k<12:
                assert d.contains(0),(k,t,d)
                vals[t]=(size,fact,[sum(v*x for v,x in zip(row,phi))for row in A])
            elif not d.contains(0):
                bad12+=1
            else:
                loose+=1
        if k<12:curr={v for t in curr for v in graft(t)}
    assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766]
    assert bad12
    print('independent literal leaf-graft outward counts:',counts,'total',sum(counts))
    print('all',sum(counts[:-1]),'through 11 enclosures contain exact target')
    print('size-12 separated failures',bad12,'remaining undecided by intervals',loose)
    print('PASS: outward corroboration; exact lower-order equality uses source proof')
if __name__=='__main__':audit()
