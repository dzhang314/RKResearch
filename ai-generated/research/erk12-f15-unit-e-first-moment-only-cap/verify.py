from fractions import Fraction as Q
from itertools import permutations

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def ip(a):return [Q(0)]+[v/(i+1) for i,v in enumerate(a)]
def ev(a,x):return sum(v*x**i for i,v in enumerate(a))
def I(a):return ev(ip(a),Q(1))
def nodal(a):
    q=[Q(1)]
    for c in a:q=mul(q,[-c,Q(1)])
    return q
J4=list(map(Q,("1/99","-2/11","10/11","-5/3","1")))
J5=list(map(Q,("-1/132","5/33","-10/11","25/11","-5/2","1")))
K=[Q(0)]+J4; L=[Q(0)]+J5
T=[Q(1),Q(-1)]
T3=mul(T,mul(T,T))
for j in range(4):assert I([Q(0)]*j+mul(K,T3))==0
for j in range(5):assert I([Q(0)]*j+mul(L,T))==0
assert [Q(3,2)*x-y for x,y in zip(ip(K),L)]==mul(K,[Q(3,4),Q(-3,4)])
knots=[(Q(8,100),Q(10,100)),(Q(27,100),Q(29,100)),
       (Q(52,100),Q(53,100)),(Q(77,100),Q(78,100))]
assert all(ev(J4,a)*ev(J4,b)<0 for a,b in knots)
assert all(a<b<c<d for (a,b),(c,d) in zip(knots,knots[1:]))
print("exact monic XT^3 quartic, four disjoint real sites and independent blind primitive identity")
piv=list(map(Q,("-4/3","-1/7","5/9","3/2")))
for s,u,x,y in permutations(piv):
    K=nodal([Q(0)]+piv)
    p=[Q(3,2)*v*s**j for j,v in enumerate(K)]
    assert all(s*ev(ip(p),r/s)==Q(3,2)*ev(ip(K),r) for r in (s,u,x,y))
    assert ev(p,x/s)==ev(p,y/s)==0 and p[-1]!=0
print("all 24 physical chronologies preserve both zero blind pivot entries")

A,B,C,Z,W=list(map(Q,("8/7","-2/5","1/9","5/6","-1/3")))
uu=[]
for d in (A,B,C):
    r=[x for x in (A,B,C) if x!=d]
    uu.append(r[0]*r[1]/(d*(d-r[0])*(d-r[1])))
U=lambda j:sum(u*d**j for u,d in zip(uu,(A,B,C)))
assert [U(j) for j in (1,2,3)]==[Q(1),Q(0),Q(0)]
r=[Q(0),Q(3,19),Q(-1,7),Q(0),Q(0),Q(0),U(4)]
M=[-x for x in r[1:]]
D_e=lambda j:Z*W*r[j]-(Z+W)*r[j+1]+r[j+2]-U(j)
D_z=lambda j:W*M[j]-M[j+1]-U(j)
assert D_e(2)==Z*W*r[2]!=0
assert all(D_e(j)==D_z(j)==0 for j in (3,4))
print("true safe fourth tail: e second can stay live; z/e third and fourth vanish")
