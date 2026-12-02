"""Independently verify all true fifth words on the literal rough-s rank-two prefix."""

from pathlib import Path
from hashlib import sha256
import sys,os
base=Path(os.environ.get("RK_FIFTH_RANKLOSS",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-rough-s-fifth-rankloss")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="ed742b3e6dd1445baa216eac377b4903fb9a533b4025ebe20bb0ec8bd89f6a2e"
for row in (base/"MANIFEST.sha256").read_text().splitlines():
    h,k=row.split()
    assert sha256((base/k).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from ranktwo import *
from itertools import product,combinations
o,z=R(1),R(0)
c=[y/R(p)for y in Y]
a,sl,ul,tl,rl=c[5],c[1],c[2],c[3],c[4]
eps=z;k=o
_,d=build(R,Y[:9],g[:9],eps,k,eta=q)
Ap=(R(1,6)-eps*sl*(1-sl))/(a*(1-a))
Bp=o/2-eps*sl-a*Ap
d1=a*a*Ap/(2*Bp)
assert all(0 not in x for x in [a,1-a,Ap,Bp,d1])
rawc=[z,a,o,o];rd=[z,-a*a/2,d1,-d1]
op=(d1+o/2)/a
assert 0 not in op
sb=R(1,60)
sa=(sl*sl/2-sb)/a
Cs=a*a*sa+sb-sl**3/3
Ds=-a*a*sa/2+d1*sb
assert 0 not in Cs and 0 not in Ds
p1=[1-op,op]
st=[sl-sa-sb,sa,sb]
pa=[1-Ap-Bp-eps,Ap,Bp,eps]
G=[[],[a],p1,st,[2*x-y for x,y in zip(pa,p1+[z,z])]]
def ck(a,b):
 e=a-b
 assert 0 in e and abs(e)<R("1e-62"),e
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def solve(M,b):
 A=[list(row)+[v]for row,v in zip(M,b)]
 for i in range(len(b)):
  j=next(j for j in range(i,len(b))if 0 not in A[j][i])
  A[i],A[j]=A[j],A[i];v=A[i][i]
  A[i]=[x/v for x in A[i]]
  for j in range(len(b)):
   if i!=j:
    v=A[j][i];A[j]=[x-v*y for x,y in zip(A[j],A[i])]
 x=[row[-1]for row in A]
 for row,v in zip(M,b):ck(dot(row,x),v)
 return x
M=[[u**j for u in rawc]for j in range(3)]+[rd]
for i in (2,3,4):
 y=c[i];need=d['gamma'][i]
 donor=c[1:i]
 target=[y,y*y/2,y**3/3+Cs*d['G'][i],Ds*d['G'][i]]
 v=solve(M,[f-dot(need,[x**j for x in donor])if j<3 else f for j,f in enumerate(target)])
 row=[z]*len(G)
 for j,x in zip((0,1,2,4),v):row[j]=x
 for j,x in zip((3,5,6),need):row[j]=x
 G.append(row)
x=[z,a,o,sl,o,ul,tl,rl]
assert all(len(row)==i for i,row in enumerate(G))
for row,y in zip(G,x):ck(sum(row,z),y)
Vp=lambda ys:[(ys[2]+ys[4])/2,ys[3],ys[5],ys[6],ys[7]]
M={'':([o]*8,o)}
for j in range(1,6):
 for ls in product('LY',repeat=j):
  w=''.join(ls)
  f,c0=M[w[1:]]
  rr,n=([dot(row,f)for row in G],c0/j)if w[0]=='L'else([y*v for y,v in zip(x,f)],c0)
  M[w]=rr,n
  e=[f-n*y**j for f,y in zip(Vp(rr),c)]
  if j<=2:
   for f in e:ck(f,z)
  if j==3:
   for i,f in enumerate(e):ck(f,e[1]*d['G'][i])
  if j>=4:
   n=j-1
   f0=[gg*v for gg,v in zip(g,e)]
   for i,y in enumerate(Y[:5]):
    L=[prod((y-x)/(Y[j]-x)for k,x in enumerate(Y[:n])if k!=j)for j in range(n)]
    ck(f0[i],dot(f0[:n],L))
D=[v-y*y/2 for v,y in zip(M['LY'][0],x)]
LD=[dot(row,D)for row in G]
mu=LD[2]/((1-a)*d1)
Q=[(v-mu*(y-a)*w)/Ds for v,y,w in zip(LD,x,D)]
actual=[[y**j for y in x]for j in range(4)]+[D,[y*d for y,d in zip(x,D)],Q]
T6=det([[v[i]for v in actual[:6]]for i in (0,1,2,3,4,5)])
assert 0 not in T6
T7=det([[v[i]for v in actual]for i in range(7)])
assert 0 in T7 and abs(T7)<R("1e-64")
T8=det([[v[i]for v in actual]for i in (0,1,2,3,4,5,7)])
assert 0 not in T8
print("original eight strict chronological rows, literal rough cubic defect with actual pooled p←s=0")
print("all 6 lower, 8 cubic, 16 fourth and 32 fifth actual word conditions verified on first five scalar labels")
print("true cubic frame rank six at t and seven at r, checked with literal row determinants")
theta=[dot(row,[y*v for y,v in zip(x,D)])for row in G]
th=(theta[2]+theta[4])/2
ck(th,a/12)
assert 0 not in th and G[4][3].is_zero()
print("actual L(Yd) at p is a/12 nonzero; Lω p write is exactly zero")
