# Outward exact rational intervals for the fixed Lobatto grids.
from fractions import Fraction
from itertools import combinations

D = 1 << 192
def ceildiv(a,b):
    return -((-a)//b)
def hull(a):
    a=Fraction(a)
    return a.numerator*D//a.denominator,ceildiv(a.numerator*D,a.denominator)
def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def neg(a):
    return -a[1],-a[0]
def mul(a,b):
    x=[v*w for v in a for w in b]
    return min(x)//D,ceildiv(max(x),D)

O,Z,T=hull(1),hull(0),hull(Fraction(1,2))
def brackets(f,ii):
    rr=[]
    for k in ii:
        l,u=Fraction(k,1000),Fraction(k+1,1000)
        assert f(l)*f(u)<0
        s=f(l)>0
        for _ in range(150):
            m=(l+u)/2
            assert f(m)!=0
            if (f(m)>0)==s:l=m
            else:u=m
        rr.append((hull(l)[0],hull(u)[1]))
    return rr
def nodes(f,ii,center):
    rr=brackets(f,ii)
    z=[Z]+[mul(T,add(O,neg(x))) for x in rr[::-1]]+([T] if center else [])+[mul(T,add(O,x)) for x in rr]
    assert all(a[1]<b[0] for a,b in zip(z,z[1:])) and z[-1][1]<D
    return z

L9=nodes(lambda x:715*x**6-1001*x**4+385*x*x-35,[363,677,899],True)
L8=nodes(lambda x:3003*x**6-3465*x**4+945*x*x-35,[209,591,871],False)
def mulfac(p,r):
    q=[Z]*(len(p)+1)
    for i,v in enumerate(p):
        q[i]=add(q[i],neg(mul(v,r)))
        q[i+1]=add(q[i+1],v)
    return q

def I(P,a):
    v=Z
    for i in reversed(range(len(P))):
        v=add(mul(v,a),mul(P[i],hull(Fraction(1,i+1))))
    return mul(a,v)
def nonzero(v):
    return v[0]>0 or v[1]<0

g9=L9+[O]
n=0
for S in combinations(range(8),5):
  P=[Z,O]
  for j in S:P=mulfac(P,g9[j])
  for x in range(8):
    if x in S:continue
    assert nonzero(I(mulfac(P,g9[x]),O)),(S,x)
    n+=1
assert n==168
print("fixed Lobatto masked quintic: 168 endpoint primitives nonzero",flush=True)
