from fractions import Fraction as Q
from math import prod
from flow import I,mul,val,nodal

c=list(map(Q,("-2/5","1/3","4/5","7/6")))
K=list(map(Q,("2/21","-1/7","5/13","-4/17")))
gam=Q(4,9);p7=Q(9,11);p6=Q(-2,3);k7=Q(1,5)
v=[k/(a-gam) for k,a in zip(K,c)]
def mark(f,p):return [a*x+p*k for a,x,k in zip(c,f,K)]
def ker(v):
    return [1/(q*prod(a-z for z in c if z!=a))for a,q in zip(c,v)]
def read(e,f,j=0):
    return sum(x*y*a**j for x,y,a in zip(e,f,c))
e=ker(v)
assert [read(e,v,j)for j in range(3)]==[0]*3
assert read(e,K)==read(e,K,1)==0 and read(e,K,2)!=0
f=[-p7*x for x in v]; f1=mark(f,p7); f2=mark(f1,p6-k7*p7)
assert f1==[-gam*p7*x for x in v]
assert f2==[-gam*gam*p7*x+(p6-(k7+gam)*p7)*k for x,k in zip(v,K)]
assert read(e,f2)==read(e,f2,1)==0 and any(x*y!=z*w for x,z in zip(f2,K)for w,y in zip(f2,K))
k=ker(K);g1=mark([Q(0)]*4,p7);g2=mark(g1,p6-k7*p7)
assert g1==[p7*x for x in K]
assert read(k,g2)==read(k,g2,1)==0
assert any(x*y!=z*w for x,z in zip(g2,K)for w,y in zip(g2,K))
print("both actual two-mark growth pathways give rank two with an independent bush vector")

# Distinct signed/exterior sites: literal R/old-cardinal/Fubini laws.
old=list(map(Q,("0","-2/3","1/9","3/7","7/9","-1/4","5/4","3/2")))
R=nodal(old[:6],Q(1));K5=nodal(old[:5],Q(1));P=nodal(old[:7],Q(1))
T=[Q(1),Q(-1)]
def pw(p,j):
    q=[Q(1)]
    for _ in range(j):q=mul(q,p)
    return q
for F in (R,K5,P):
    IF=[Q(0)]+[x/(j+1)for j,x in enumerate(F)]
    for j in range(1,5):
        assert I(mul(pw(T,j),IF),Q(1),Q(1))==I(mul(pw(T,j+1),F),Q(1),Q(1))/(j+1)
for j in (1,2):
    assert I(mul(pw(T,j),mul(K5,[*K5[1:]])),Q(1),Q(1))>0
print("exact signed-site old primitive transport and both positive TX / T^2X tests")
