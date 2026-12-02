"""Literal exact changed-mode rough-s ingress through grade four."""
from itertools import combinations,product
from polys import ar,sum_poly
from math import prod
from field import K as Q,E,p,s,u,t,r,a,l,lo,hi
o,z=Q(1),Q(0)
mul,lp,nd,ev,ip,J,dv=ar(Q)
dot=lambda a,b:sum(v*w for v,w in zip(a,b))
def solve(M,b):
    U=[list(row)+[v]for row,v in zip(M,b)]
    for i in range(len(M)):
        j=next(j for j in range(i,len(M))if U[j][i])
        U[i],U[j]=U[j],U[i]
        q=U[i][i];U[i]=[v/q for v in U[i]]
        for j in range(len(M)):
            if i!=j:
                w=U[j][i];U[j]=[v-w*q for v,q in zip(U[j],U[i])]
    out=[row[-1]for row in U]
    assert all(dot(row,out)==v for row,v in zip(M,b))
    return out

p,s,u,t,r,a,l=map(Q,[p,s,u,t,r,a,l])
Y=[p,s,u,t,r,a,l,lo,hi,z,o]
assert all(abs(E(x-y))>E(Q(".0199"))for i,x in enumerate(Y)for y in Y[:i])
assert J(nd(Y))==0
Cof=[nd(y for j,y in enumerate(Y)if j!=i)for i in range(11)]
g=list(map(J,Cof))
mass=[v/ev(f,y)for v,f,y in zip(g,Cof,Y)]
assert all(abs(E(w))>E(Q(".0268"))for w in mass)
assert any(E(w)<0 for w in mass)and any(E(w)>0 for w in mass)
assert all(dot(mass,[y**k for y in Y])==o/(k+1)for k in range(12))
yy=[y/p for y in Y]
_,s,u,t,r,a,_,_,_,_,_=yy
d1=Q(6,5)
Tap=Q(1,60)
cross=(d1+o/2)/a
A=(s*s/2-Tap)/a
E2s=a*a*A+Tap-s**3/3
D3s=-a*a*A/2+d1*Tap
assert E2s and D3s
old=[z,a,o,o];do=[z,-a*a/2,d1,-d1]
# Actual first s row truthful in degree two only.
G=[[],[a],[o-cross,cross],[s-A-Tap,A,Tap]]
prev=[z,a,o,s];de=[z,-a*a/2,d1,z]
avg=solve([[y**j for y in prev]for j in range(3)]+[de],[o,o/2,o/3,z])
G.append([2*v-w for v,w in zip(avg,G[2]+[z,z])])
assert avg[-1]
Sg=[g[1]*(y-p)/(gi*(Y[1]-p))for y,gi in zip(Y,g)]
assert Sg[0]==z and Sg[1]==o
M4=[[y**j for y in old]for j in range(3)]+[do]
Vm=[[y**3 for y in old],[y*d for y,d in zip(old,do)],[z]*4]
def fm(k):return [o,yy[k],yy[k]**2,z]
def ff(i):
    y=yy[i];return [y,y*y/2,y**3/3+E2s*Sg[i],D3s*Sg[i]]
def bg(i):
    d=solve(M4,ff(i));return [dot(row,d)-(yy[i]**4/4 if k==0 else z)for k,row in enumerate(Vm)]
def act(i):
    d=solve(M4,fm(i));v=[yy[i]**3,z,Sg[i]]
    return [x-dot(row,d)for x,row in zip(v,Vm)]

rawd=[z,-a*a/2,d1,z,-d1]
rawc=[z,a,o,s,o];om=[z,z,z,o,z]
out=lambda row,k:[dot(row,[v**3 for v in rawc])-(yy[k]**4/4),dot(row,[x*y for x,y in zip(rawc,rawd)]),dot(row,om)]
E=out([avg[0],avg[1],avg[2],avg[3],z],0)
S=out(G[3]+[z,z],1)
U=bg(2)
Ls=act(1);Lu=act(2)
T=bg(3)
at=lambda j,y:prod((y-x)/(Y[j]-x)for i,x in enumerate(Y[:3])if i!=j)
v=[g[k]*at(k,Y[3])/g[3]for k in range(3)]
rhs=[v[0]*a+v[1]*b+v[2]*c-t0 for a,b,c,t0 in zip(E,S,U,T)]
mt=[[a,b,-v[2]*a]for a,b in zip(Ls,Lu)]
# The first two s/u rows pay all three original t reads by the
# exact quadratic gate.  Choose u<-s = 1; that direction is a gauge.
uTap=o
t0,t1=solve([r[:2]for r in mt[:2]],rhs[:2])
assert mt[2][0]*t0+mt[2][1]*t1==rhs[2]
tTap=[t0+v[2]*uTap,t1]
print("true t three source conditions paid; its two genuine taps nonzero",bool(tTap[0]),bool(tTap[1]))
assert all(tTap)
target=lambda k:[dot([E[i],S[i],U[i]+uTap*Ls[i]],[g[j]*at(j,Y[k])/g[k]for j in range(3)])for i in range(3)]
def put(k,ix,taps):
    vals=[a-dot(taps,[fm(j)[i]for j in ix])for i,a in enumerate(ff(k))]
    b=solve(M4,vals);row=[z]*len(G)
    for j,v in zip((0,1,2,4),b):row[j]=v
    for j,v in zip(ix,taps):row[{1:3,2:5,3:6}[j]]=v
    G.append(row)
put(2,[1],[uTap])
put(3,[1,2],tTap)
D3=list(zip(Ls,Lu,act(3)))
for k in range(4,9):
    v=solve(D3,[a-b for a,b in zip(target(k),bg(k))])
    put(k,[1,2,3],v)
# The silent scalar reverse-one endpoint needs only the actual clock.
G.append([1/p]+[z]*(len(G)-1));G.append([z]*len(G))
c=[z,a,o,s,o,*yy[2:9],1/p,z]
assert len(c)==len(G)==14
assert all(len(row)==i and sum(row)==u for i,(row,u)in enumerate(zip(G,c)))
truth={"":([o]*14,o)}
pool=lambda q:[(q[2]+q[4])/2,q[3],*q[5:12]]
for i in range(1,5):
    for word in map("".join,product("LY",repeat=i)):
        q,cf=truth[word[1:]]
        v,n=([dot(row,q)for row in G],cf/i)if word[0]=="L"else([a*b for a,b in zip(c,q)],cf)
        truth[word]=v,n
        err=[a-n*b**i for a,b in zip(pool(v),yy)]
        if i<=2:assert not any(err)
        if i==3:assert all(err[j]==err[1]*Sg[j]for j in range(9))
        if i==4:
            h=[sum([g[j]*err[j]*at(j,y)for j in range(3)])for y in Y[:9]]
            assert h==[a*b for a,b in zip(g,err)]
d=[v-y*y/2 for v,y in zip(truth["LY"][0],c)]
Jd=[dot(row,d)for row in G]
eta=Jd[2]/((1-a)*d1)
W=[(ld-eta*(y-a)*dd)/D3s for ld,y,dd in zip(Jd,c,d)]
assert all([W[k]==z for k in (0,1,2,4)])
assert pool(W)==Sg[:9]
basis=[[y**k for y in c]for k in range(4)]+[d,[y*x for y,x in zip(c,d)],W]
solve([[v[k]for v in basis]for k in range(7)],[o]+[z]*6)
print("all true scalar cubic errors use one live R(Y−p) profile; literal seven-coordinate cubic frame full already at t")
print("all 16 original fourth word errors pay exact R P2; true s,u,t donor matrix invertible")
