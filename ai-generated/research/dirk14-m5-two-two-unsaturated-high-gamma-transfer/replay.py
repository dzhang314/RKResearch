#!/usr/bin/env python3
"""Fixed small primitive guards in the unsaturated high-gamma grade transfer."""
from itertools import permutations
from math import isqrt,prod
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly=None
D=[1,-27,225,-825,1485,-1287,429]
C={
 1237:[366,263,263,209,263,263],
 1361:[295,141,141,1045,141,141],
 202751:[155223,119350,119350,28437,119350,119350],
 202987:[56164,103991,103991,137018,103991,103991],
}
def hor(f,x):
    z=0
    for c in reversed(f):z=z*x+c
    return z
def lin(f,a):
    q=[f[-1]]
    for c in reversed(f[1:-1]):q.append(c+a*q[-1])
    q.reverse()
    r=f[0]+a*q[0]
    assert [r-a*q[0]]+[q[j-1]-a*q[j] for j in range(1,len(q))]+[q[-1]]==f
    return q,r
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def run(p,want):
    assert p>7 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
    rs=[j for j in range(p) if hor(D,j)%p==0]
    assert len(rs)==6 and 0 not in rs and 1 not in rs
    inv=pow(420,-1,p)
    def J(f,a):
        assert all(420%(j+1)==0 for j in range(len(f)))
        return hor([0]+[v*(420//(j+1)) for j,v in enumerate(f)],a)*inv%p
    data=[]
    for a,r in permutations(rs,2):
        q,u=lin(D,a);P,v=lin(q,r)
        assert u%p==v%p==0
        Q=mul(P,[-r,1]);assert [x%p for x in Q]==[x%p for x in q]
        fj=[
          ([0]+P,a,0),(mul([0,-a,1],P),a,0),
          (mul(mul([-1,1],[-a,1]),P),1,a),
          ([0]+Q,a,0),([0]+Q,r,0),(mul([1,-1],Q),1,r)
        ]
        out=[]
        for f,b,c in fj:
            v=(J(f,b)-J(f,c))%p
            assert v
            if nmod_poly is not None:
                s=nmod_poly(f,p).integral()
                assert (int(s(b))-int(s(c)))%p==v
            out.append(v)
        data.append(out)
    result=[prod(c)%p for c in zip(*data)]
    assert result==want
    print(p,"30 ordered roots; six nonzero integral products",result)
if __name__=='__main__':
    for p,w in C.items():run(p,w)
