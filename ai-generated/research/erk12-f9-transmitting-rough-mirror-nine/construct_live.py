"""A truly transmitting rough mirror, with paid literal old subtraction."""
from pathlib import Path
from hashlib import sha256
import os,sys
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-paid-rough-mirror-nine"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="638275797f828f143cfd07640f54b5c82f7b56c85cb8c13870bff93a744c6a3a"
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,f=line.split()
    assert sha256((base/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from construct import (K,Z,O,A0,D,CF,X,la,L,old_r,r,H,H5,ev,rank)
from construct import (pad,integ,moments,d,rt,add,scale,solve,multi,size,kbox)
theta=K("1/5")
tap=theta/la[-1]
assert tap and abs(kbox(tap))>1
xx=X[5:]
def lx(j):return [v*x**j for x,v in zip(X,la,strict=True)]
G=[lx(j)[5:]for j in range(3)]
w0=list(map(K,(1,2,3,0)))
w0x=[u*x for u,x in zip(w0,xx,strict=True)]
J5=[v+[r**j]for j,v in enumerate(G)]+[w0+[-theta],w0x+[-theta*r]]
assert rank(J5)==5
F=[]
for h in H:F.append(solve(J5,[moments(h,w)for w in ("B","CB","CCB","BB","BCB")])[0])
P=[(i,j)for i in range(4)for j in range(i)]
L1=add(G[1],G[0],-r)
L2=add(w0,scale(G[0],theta))
rows=[];target=[]
for h,f in zip(H,F,strict=True):
    rows.extend(([L1[i]*f[j]for i,j in P],[L2[i]*f[j]for i,j in P]))
    t=moments(h,"BB")
    target.extend((moments(h,"CBB")-r*t+theta*(X[-1]-r)*f[4],
                   moments(h,"BBB")+theta*d(w0,f[:4])))
SV,J4=solve(rows,target)
S=[[Z]*4 for _ in range(4)]
for (i,j),v in zip(P,SV,strict=True):S[i][j]=v
nT=add(w0,rt(G[0],S),-O)
assert not nT[-1]
for i,f in enumerate(H5[2:],2):
    if i<4:F.append(solve([G[0]+[O],G[1]+[r],w0+[-theta]],
                           [moments(f,w)for w in ("B","CB","BB")])[0])
    else:F.append(solve([G[0]+[O]],[moments(f,"B")])[0])
Y=list(map(ev,H5))
Fs=S+[nT]
fan=[solve([a[:5]for a in Y],[q[i]-d(y[5:],f)for y,q in zip(Y,F,strict=True)])[0]
     for i,f in enumerate(Fs)]
B=[[Z]*9 for _ in range(5)]+[a+b for a,b in zip(fan[:4],S,strict=True)]
nu=fan[4]+nT
assert nu[-1]==Z
assert any(d(nu,ev(f))for f in H)
V=[add(rt(lx(j),B),scale(nu,r**j))for j in range(3)]
assert all(v[-1]==Z for v in V)
C=lambda u:[a*b for a,b in zip(u,X,strict=True)]
Q=[("B",V[0],H5),("CB",V[1],H5[:4]),("BB",add(rt(V[0],B),nu,-theta),H5[:4]),
   ("CCB",V[2],H),("CBB",add(rt(V[1],B),nu,-theta*X[-1]),H),
   ("BCB",add(rt(C(V[0]),B),nu,-theta*r),H),
   ("BBB",add(rt(rt(V[0],B),B),rt(nu,B),-theta),H)]
count=0
for w,a,inputs in Q:
    for f in inputs:
        assert d(a,ev(f))==moments(f,w),w
        count+=1
assert count==21
Ecols=[ev(c)for c in zip(*D,strict=True)]
Jcols=[ev(integ(c))for c in zip(*D,strict=True)]
A=[row[:]for row in A0]
for i,row in enumerate(B):
    if i==8:
        A.append([a+d(nu,e)for a,e in zip(pad(A0[old_r],9),Ecols,strict=True)]+[-x for x in nu[:8]])
    a=[v[i]-d(row,w)for v,w in zip(Jcols,Ecols,strict=True)]
    if i==8:a[old_r]-=tap
    A.append(a+row[:i]+([tap]if i==8 else []))
b=[Z]*9+la[:8]+[-O,la[8]]
b[0],b[7],b[8]=L[:3]
b[old_r]=O
Ab=[row[:]for row in A]
Ab[-1][old_r]+=tap
Ab[-1][-1]-=tap
assert [len(row)for row in A]==list(range(19))
assert [sum(row,Z)for row in A]==CF+X[:8]+[r,X[-1]]
assert all(pad(row,19)!=pad(prev,19)for i,row in enumerate(A)for prev in A[:i])
print("Nineteen distinct strict rows and live actual compensated mirror tap")
print("All 21 true word equations including four original transmitting corrections",J4)
