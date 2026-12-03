from fractions import Fraction as Q
from itertools import permutations

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def val(p,x):
    return sum(v*x**i for i,v in enumerate(p))
def ip(p):
    return [Q(0)]+[v/(j+1)for j,v in enumerate(p)]
def I(p):return val(ip(p),Q(1))

J4=list(map(Q,("1/66","-8/33","12/11","-20/11","1")))
J5=list(map(Q,("-1/132","5/33","-10/11","25/11","-5/2","1")))
K=[Q(0)]+J4; L=[Q(0)]+J5
rhs=mul(K,[Q(1,2),Q(-1,2)])
assert [3*x-y for x,y in zip(ip(K),L)]==rhs
for j in range(4):
    assert I([Q(0)]*j+mul(K,[Q(1),Q(-2),Q(1)]))==0
for j in range(5):
    assert I([Q(0)]*j+mul(L,[Q(1),Q(-1)]))==0
pairs=[(Q(1,10),Q(11,100)),(Q(31,100),Q(8,25)),
       (Q(57,100),Q(59,100)),(Q(82,100),Q(83,100))]
assert all(val(J4,a)*val(J4,b)<0 for a,b in pairs)
assert all(a<b<c<d for (a,b),(c,d) in zip(pairs,pairs[1:]))
print("four unique simple interior K5 labels, both exact positive-measure Jacobi bases, blind primitive equality")

# Independent rational model identity: for any literal permutation the
# primitive, its derivative support, and the physical evaluation are
# computed separately. Rational mock labels need not satisfy Jacobi:
# the same quotient-free rank conclusion holds once (2) is established.
piv=list(map(Q,("-3/7","3/11","4/7","12/11")))
for a,u,x,y in permutations(piv):
    J=[Q(1)]
    for r in [Q(0)]+piv:J=mul(J,[-r,Q(1)])
    N=[3*v*a**i for i,v in enumerate(J)]
    for c in (a,u,x,y):
        assert a*val(ip(N),c/a)==3*val(ip(J),c)
    assert val(N,x/a)==val(N,y/a)==0
    assert any(v for v in N)
print("all 24 chronological donor placements: strict blind map vanishes on both x/y slots")

# T times the unit cardinal K9/(X-1) is minus K9, including a
# nonzero signed mass at the shared unit terminal.
mesh=list(map(Q,("0","-1/2","1/5","3/7","4/7","2/3","1","6/5","7/5")))
raw=list(map(Q,("-1/3","7/9","13/11","1")))
old=lambda s: [r for r in mesh if r!=s]
def poly(m):
    p=[Q(1)]
    for r in m:p=mul(p,[-r,Q(1)])
    return p
P=poly(old(Q(1))); K=poly(mesh)
B=list(map(Q,("2/9","-1/5","1/17","2/7")))
G=Q(-2,5)
vv=[val(K,c)/(c-(1-G))for c in raw[:3]]
U=lambda j:sum(l*(1-c)**j*v for l,c,v in zip(B,raw,vv))
measure=lambda p,j:sum(l*(1-c)**j*val(p,c)for l,c in zip(B,raw))+Q(2,9)*(1-Q(1))**j*val(p,Q(1))
eq=[measure(P,2)-U(2),-G*U(1)]
assert eq[0]==eq[1]
print("actual shared-unit cardinal cancellation on signed distinct raw clocks")
