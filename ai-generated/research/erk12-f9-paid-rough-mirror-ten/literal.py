"""Independent outward physical reconstruction and all 50 original word reads."""
from bound import KA,Q,contract,z,o,arb
from model import A0,D,CF,X,la,r,L,old_r,pad,ev,integ,H,K3,Z,moments
from itertools import product
B,nu=contract(False)
xx=list(map(KA,X))
la0=list(map(KA,la))
rr=KA(r)
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),z)
def right(a,m):return [dot(a,w)for w in zip(*m,strict=True)]
def eq(a,b):
    d=a-b
    assert d.contains(0) and abs(d)<Q("1e-40"),d
V=[]
for j in range(4):
    V.append([a+rr**j*b for a,b in zip(right([x**j*y for x,y in zip(xx,la0,strict=True)],B),nu,strict=True)])
count=0
for d in range(1,5):
    F=[[Z]*j+K3 for j in range(7-d)]if d<4 else H
    for w in ("".join(q)+"B" for q in product("BC",repeat=d-1)):
        j=len(w)-len(w.lstrip("C")); a=V[j][:]
        for x in w[j+1:]:a=right(a,B)if x=="B"else [u*v for u,v in zip(a,xx,strict=True)]
        for f in F:
            eq(dot(a,list(map(KA,ev(f)))),KA(moments(f,w)))
            count+=1
for f in H:
    eq(dot(nu,list(map(KA,ev(f)))),z)
    count+=1
assert count==50
Ecols=[list(map(KA,ev(c)))for c in zip(*D,strict=True)]
Jcols=[list(map(KA,ev(integ(c))))for c in zip(*D,strict=True)]
A=[list(map(KA,row))for row in A0]
for i,row in enumerate(B):
    assert all(x==z for x in row[i:])
    A.append([v[i]-dot(row,w)for v,w in zip(Jcols,Ecols,strict=True)]+row[:i])
last=[KA(a)+dot(nu,w)for a,w in zip(pad(A0[old_r],9),Ecols,strict=True)]
A.append(last+[-a for a in nu])
b=[z]*9+la0+[-o]
b[0],b[7],b[8]=map(KA,L[:3])
b[old_r]=o
assert len(b)==len(A)==19 and [len(row)for row in A]==list(range(19))
c=[sum(row,z)for row in A]
for y,v in zip(c,list(map(KA,CF))+xx+[rr],strict=True):eq(y,v)
assert all(any(not (v-(prev[j]if j<len(prev)else z)).contains(0)
               for j,v in enumerate(row))for i,row in enumerate(A)for prev in A[:i])
assert max(abs(v)for v in nu)>Q("500")
assert min(abs(v)for v in la0)>Q("0.063")
assert max(abs(v)for row in B for v in row)<Q("27005")
for j in range(12):eq(dot(b,[x**j for x in c]),o/(j+1))
print("Rebuilt nineteen distinct strict physical rows and all 50 original word/rough enclosures")
print("Real mixed-sign clean masses have |lambda| > .063, and max raw |B| < 27005")
