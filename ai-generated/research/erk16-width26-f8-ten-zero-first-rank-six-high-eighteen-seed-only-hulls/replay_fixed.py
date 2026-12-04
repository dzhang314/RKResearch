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
def primitive(J,a):
    T=[Z,O]
    for j in J:T=mulfac(T,j)
    v=Z
    for i in reversed(range(len(T))):
        v=add(mul(v,a),mul(T[i],hull(Fraction(1,i+1))))
    return mul(a,v)
def nonzero(v):
    return v[0]>0 or v[1]<0

C=[]
for d in range(2,6):
    k=0
    for S in combinations(L9,d):
        assert nonzero(primitive(S,O)),S
        k+=1
    C.append(k)
assert C==[28,56,70,56]
print("Lobatto nine earlier-unit primitives:",C)

C=[]
for d in range(4):
    k=0
    for S in combinations(L8,d):
        for a in L8[1:]:
            if a in S:continue
            assert nonzero(primitive(S,a)),(S,a)
            k+=1
    C.append(k)
assert C==[6,36,90,120]
print("Lobatto eight proper primitives:",C)
