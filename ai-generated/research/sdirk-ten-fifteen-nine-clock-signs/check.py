"""Independent exact star-parity audit, using explicit Gauss roots and Lagrange integrals."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions are required")
def I(x,y=None):
    return (F(x),F(x if y is None else y))
def add(a,b):
    return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    z=[x*y for x in a for y in b];return min(z),max(z)
def div(a,b):
    assert b[0]*b[1]>0
    return mul(a,(1/b[1],1/b[0]))
def sc(a,x):return mul(a,I(x))
def root(a):
    assert a[0]>=0
    scale=10**12
    def fl(x):
        return isqrt(x.numerator*scale**2//x.denominator)
    lo,hi=F(fl(a[0]),scale),F(fl(a[1])+1,scale)
    assert lo*lo<=a[0] and hi*hi>a[1]
    return lo,hi
r70=root(I(70))
rt2=root(I(2))
up=sc(add(I(35),sc(r70,2)),F(1,63))
um=sc(sub(I(35),sc(r70,2)),F(1,63))
yp,ym=root(up),root(um)
ys=[neg(yp),neg(ym),I(0),ym,yp]
us=[up,um,I(0),um,up]
nodes=[sc(add(I(1),y),F(1,2))for y in ys]
assert all(x[1]<y[0] for x,y in zip(nodes,nodes[1:]))
def gamma(s):
    # Synthetic division of 63*y^5-70*y^3+15*y by y-v, v^2=s.
    # Integral of the cardinal on [-1,1], divided by four.
    s2=mul(s,s)
    n=add(add(I(F(63,5)),sc(sub(sc(s,63),I(70)),F(1,3))),
            add(sub(sc(s2,63),sc(s,70)),I(15)))
    d=sc(add(sub(sc(s2,315),sc(s,210)),I(15)),2)
    return div(n,d)
expected=[(1,1,1),(1,1,1),(0,0,1),(0,0,1),(0,1,1)]
for j,ss in enumerate(us):
    g=gamma(ss)
    assert g[0]>0
    nodes_j=nodes[:j]+nodes[j+1:]
    counts=[0,0,0]
    locations=[]
    for rootclock in (mul(g,sub(I(2),rt2)),mul(g,add(I(2),rt2))):
        if rootclock[1]<nodes_j[0][0]:locations.append('left of all')
        elif rootclock[0]>nodes_j[-1][1]:locations.append('right of all')
        else:
            choices=[k for k in range(3)
                         if nodes_j[k][1]<rootclock[0] and rootclock[1]<nodes_j[k+1][0]]
            assert len(choices)==1
            counts[choices[0]]+=1
            locations.append(f'gap {choices[0]+1}')
    ans=tuple(1-(k%2) for k in counts)
    assert ans==expected[j]
    print(j+1,locations,*(('even','odd')[v] for v in ans))
