"""Original strict reverse prefix proof and independent genuine old source-word landing."""
from math import prod
from itertools import product
from verify import *

def dot(a,b):
    return sum((v*w for v,w in zip(a,b)),z)
def ck(a,b):
    c=a-b
    assert 0 in c and abs(c)<aQ("1e-39"),c
def solve(M,rhs):
    A=[list(row)+[v]for row,v in zip(M,rhs)]
    for i in range(len(A)):
        j=next(j for j in range(i,len(A))if 0 not in A[j][i])
        A[i],A[j]=A[j],A[i];v=A[i][i]
        A[i]=[q/v for q in A[i]]
        for j in range(len(A)):
            if j!=i:
                v=A[j][i];A[j]=[x-v*y for x,y in zip(A[j],A[i])]
    return [row[-1]for row in A]

ys=[o,s,u,t,r/p]
a=aQ(1,4)
De=lambda y:y*(y-1)
CE=lambda y:De(y)*(y-a)
BaseD=lambda y:a*(y*y/2-y**3/3)/2
BaseP=lambda y:(1+a)*y**3/3-a*y*y/2-y**4/4
Ld=lambda x:v0*(x-s)/(1-s)+v1*(x-1)/(s-1)
K=3*(1-p*s)
pp=[(2*(1-p*y)+K*(y-1))*Ld(y)/g for y,g in zip(ys,gys)]
dd=[(1-p*y)*Ld(y)/g for y,g in zip(ys,gys)]
ck(pp[0],-o/12);ck(pp[1],o/192)
ck(dd[0],-o/24);ck(dd[1],o/96)
vk=(dd[2]-BaseD(u))/(a*De(s)/2)
ck(pp[2],BaseP(u)+vk*CE(s))
def actions(i,ct=z):
    y=ys[i]
    u0=solve([[a*De(s)/2,a*De(u)/2],[CE(s),CE(u)]],
             [dd[i]-BaseD(y)-a*ct*De(t)/2,pp[i]-BaseP(y)-ct*CE(t)])
    return u0
gs=actions(3);gt=actions(4,aR)
assert all(0 not in x for x in (vk,*gs,*gt))
G=[[],[a],[-5*o,6*o],[o/24,4*o/9,o/72],[20*o/3,-86*o/9,-o/9,4*o]]
C=[z,a,o,o]
dc=[z,-a*a/2,o,-o]
M=[[v**i for v in C]for i in range(3)]+[dc]
def insert(y,g,which):
    earlier=[s,u,t][:len(g)]
    q=solve(M,[y**(k+1)/(k+1)-dot(g,[v**k for v in earlier])for k in range(3)]+[z])
    f=[z]*which
    for j,c in zip((0,1,2,4),q):f[j]=c
    for j,c in zip((3,5,6),g):f[j]=c
    return f
G.extend([insert(u,[vk],5),insert(t,gs,6),insert(r/p,gt+[aR],7)])
c=[z,a,o,s,o,u,t,r/p]
assert all(len(row)==i for i,row in enumerate(G))
for row,y in zip(G,c):ck(sum(row,z),y)
def pool(v):
    return [(v[2]+v[4])/2,v[3],v[5],v[6],v[7]]
W={"":([o]*8,[o])}
for n in range(1,5):
    for j in product("LY",repeat=n):
        U="".join(j);w,f=W[U[1:]]
        if U[0]=="L":
            w=[dot(row,w)for row in G];f=ip(f)
        else:
            w=[a*b for a,b in zip(c,w)];f=[z]+f
        W[U]=(w,f)
        if n<=3:
            for a,b in zip(pool(w),[ev(f,y)for y in ys]):ck(a,b)
d=[q-y*y/2 for q,y in zip(W["LY"][0],c)]
ck(d[2],o);ck(d[4],-o)
cd=[y*d for y,d in zip(c,d)]
cal=[0,1,2,4,6,7]
rs=[[v**i for v in c] for i in range(4)]+[d,cd]
solve([[a[k]for a in rs]for k in cal],[o]+[z]*5)
for a,b in zip(pool([dot(row,cd)for row in G]),dd):ck(a,b)
for a,b,y in zip(pool([dot(row,[v**3 for v in c])for row in G]),pp,ys):ck(a-y**4/4,b)
# [0,p,t,r] decoder with actual half-mass p pooling.
Y4=[z,o,t,r/p]
L=[]
for j,y in enumerate(Y4):
    q=nd(x for i,x in enumerate(Y4)if i!=j);L.append([v/ev(q,y)for v in q])
T=[[2*o],[],[vk],gs,gt+[aR]]
early=ys[:4]
def lag(i,x):
    return prod((x-z)/(early[i]-z)for j,z in enumerate(early)if i!=j)
mat=[[pp[i],dd[i]]for i in (0,3)]
works=0
for U,(w,f) in W.items():
    if len(U)!=4:continue
    w0=[w[0],(w[2]+w[4])/2,w[6],w[7]]
    dc0=[sum(v*q[k]for v,q in zip(w0,L))for k in range(4)]+[z]
    q=[x-y for x,y in zip(f,dc0)]
    A,B=solve(mat,[ev(q,o),ev(q,t)])
    expose=[A*a+B*b for a,b in zip(pp,dd)]
    for y,v,a in zip(ys,pool(w),expose):ck(ev(f,y)-v,a)
    prs=[ev(q,ys[i])-expose[i]for i in (1,2,3)]
    ck(prs[2],z)
    vr=[-y*ev([b/(j+1)for j,b in enumerate(q)],y)+dot(g,prs)for y,g in zip(ys,T)]
    ck(gys[4]*vr[4],sum(g*vr[j]*lag(j,ys[4])for j,g in enumerate(gys[:4])))
    # Audit the original pure read's allowed null functional on every genuine word,
    # not just the three compensated model coefficient equations.
    sr=[gys[k]*(vr[k]-q[3]*pp[k])for k in range(4)]
    r1=sum(v*lag(k,tau)for k,v in enumerate(sr))
    rz=sum(v*lag(k,zeta)for k,v in enumerate(sr))
    ck(AZ*r1-A1*rz,z)
    works+=1
assert works==16
print("literal strict rough-p pair, true cubic rank six, 14 lower words; all 16 genuine fourth r and highest-null pairings bind on original rows")
