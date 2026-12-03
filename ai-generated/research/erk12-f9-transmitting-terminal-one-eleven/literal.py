"""Actual retained unit row and transmitting words in primal X, not reflected T."""
from bound import KA,Q,contract,z,o
from model import A0,D,CF,X,la,r,tap,L,old_r,pad,ev,integ,H,K3,Z,moments,T
from itertools import product
B,nu=contract(False)
xx=list(map(KA,X)); bw=list(map(KA,la));rr=KA(r);tx=KA(tap)
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),z)
def right(a,m):return [dot(a,w)for w in zip(*m,strict=True)]
def scale(a,u):return [u*x for x in a]
def add(a,b,u=o):return [x+u*y for x,y in zip(a,b,strict=True)]
def C(a):return [x*y for x,y in zip(a,xx,strict=True)]
def eq(a,b):
    d=a-b
    assert d.contains(0)and abs(d)<Q("1e-48"),d
theta=bw[-1]*tx
eq(theta,rr-1)
V=[add(right([x**j*w for x,w in zip(xx,bw,strict=True)],B),nu,rr**j)for j in range(5)]
assert all(u[-1]==z for u in V)
count=0
for d in range(1,6):
    F=[[Z]*j+K3 for j in range(8-d)]if d<5 else H
    for w in ("".join(p)+"B"for p in product("BC",repeat=d-1)):
        j=w.index("B")
        a=V[j][:]
        if w.count("B")>1:
            tail=w[j+1:];k=tail.index("B")
            for _ in range(k):a=C(a)
            a=add(right(a,B),nu,-theta*rr**k)
            for u in tail[k+1:]:a=right(a,B)if u=="B"else C(a)
        for f in F:
            eq(dot(a,list(map(KA,ev(f)))),KA(moments(f,w)))
            count+=1
for i in range(5):
    f=list(map(KA,ev([Z]*i+K3)))
    eq(dot(nu,f),z)
    count+=1
    if i<4:
        eq(dot(right(nu,B),f),z)
        count+=1
for f in H:
    v=list(map(KA,ev(f)))
    eq(dot(right(right(nu,B),B),v),z)
    eq(dot(right([a*KA(b)for a,b in zip(nu,T,strict=True)],B),v),z)
    count+=2
assert count==116

Ecols=[list(map(KA,ev(c)))for c in zip(*D,strict=True)]
Jcols=[list(map(KA,ev(integ(c))))for c in zip(*D,strict=True)]
A=[list(map(KA,row))for row in A0]
for i,row in enumerate(B):
    assert all(x==z for x in row[i:])
    if i==8:
        A.append([KA(a)+dot(nu,w)for a,w in zip(pad(A0[old_r],9),Ecols,strict=True)]+[-v for v in nu[:8]])
    pre=[u[i]-dot(row,w)for u,w in zip(Jcols,Ecols,strict=True)]
    if i==8:pre[old_r]-=tx
    A.append(pre+row[:i]+([tx]if i==8 else []))
b=[z]*9+bw[:8]+[-o,bw[8]]
b[0],b[7],b[8]=map(KA,L[:3])
b[old_r]=o
Ab=[a[:]for a in A]
Ab[-1][old_r]+=tx
Ab[-1][-1]-=tx
assert [len(a)for a in A]==list(range(19))
c=[sum(a,z)for a in A]
for v,u in zip(c,list(map(KA,CF))+xx[:8]+[rr,o],strict=True):eq(v,u)
assert all(any(not (v-(old[j]if j<len(old)else z)).contains(0)
               for j,v in enumerate(a))for i,a in enumerate(A)for old in A[:i])
assert abs(tx)>Q("4.5") and max(abs(v)for row in B for v in row)<Q("16.7")
assert min(abs(v)for v in bw)>Q("0.04")
for j in range(12):eq(dot(b,[x**j for x in c]),o/(j+1))
print("Nineteen distinct strict rows, actual retained unit and signed transmitting taps")
print("All 116 original primal-X and rough-path checks; |tap| > 4.5, max raw |B| < 16.7")
