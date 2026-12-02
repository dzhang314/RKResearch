"""Literal rough only in the shifted profile; original fifth prefix audit."""
from shifted_exact import *
from shifted_fifth import dot
from itertools import product,combinations
o,z=R(1),R(0)
y=[v/p for v in Xy]
s,u,t,r,a=y[1:6]
d1=R(6,5)
bs=R(1,60)
As=(s*s/2-bs)/a
ds=-a*a/2
C=As*a*a+bs-s**3/3
D=ds*As+d1*bs
assert 0 not in C and 0 not in D
source=[g[1]*(q-H)/(gg*(s-H))for q,gg in zip(y,g)]
Hc=[v/source[0]for v in source]
A0=(d1+o/2)/a
G=[[],[a],[o-A0,A0],[s-As-bs,As,bs]]
prev=[z,a,o,s];dd=[z,ds,d1,z]
avg=solve([[a**i for a in prev]for i in (0,1,2)]+[dd],[o,o/2,o/3+C*source[0],D*source[0]])
e=avg[-1]
G.append([2*v-w for v,w in zip(avg,G[2]+[z,z])])
c0=[z,a,o,o];dd=[z,ds,d1,-d1]
M=[[a**i for a in c0]for i in (0,1,2)]+[dd]
D0=lambda x:x*(x-1)
don=[[x*D0(x),D0(x),h-x]for x,h in zip(y,Hc)]
F,ls,lp=fr(H,s)
target=lambda i:[(g[0]*lp(y[i])*v+g[1]*ls(y[i])*w)/g[i]+g[0]*lp(y[i])*e*t0/g[i]
                 for v,w,t0 in zip(F(o),F(s),don[1])]
def ck(a,b):
    c0=a-b
    assert 0 in c0 and abs(c0)<R("1e-69"),c0
assert 0 not in det([don[1],don[2],don[3]])
for i in (2,3,4):
    js=list(range(1,i))
    A=[list(a) for a in zip(*(don[j]for j in js))]
    v=[a-b for a,b in zip(target(i),F(y[i]))]
    g0=solve(A[:len(js)],v[:len(js)])
    for row,w0 in zip(A,v):ck(dot(g0,row),w0)
    b=[y[i],y[i]**2/2,y[i]**3/3+C*source[i],D*source[i]]
    b=[v-dot(g0,[y[j]**k for j in js])if k<3 else v for k,v in enumerate(b)]
    vv=solve(M,b)
    row=[z]*len(G)
    for j,w in zip((0,1,2,4),vv):row[j]=w
    for j,w in zip((3,5,6),g0):row[j]=w
    G.append(row)
cl=[z,a,o,s,o,u,t,r]
assert list(map(len,G))==list(range(8))
for w,y0 in zip(G,cl):ck(sum(w,z),y0)
pool=lambda v:[(v[2]+v[4])/2,v[3],v[5],v[6],v[7]]
ord={'':([o]*8,o)}
Bv=[]
for k in range(1,6):
 for W in map("".join,product("LY",repeat=k)):
    u0,c=ord[W[1:]]
    if W[0]=="L":u0,c=[dot(row,u0)for row in G],c/k
    else:u0=[v*y for v,y in zip(u0,cl)]
    ord[W]=u0,c
    d=[v-c*yy**k for v,yy in zip(pool(u0),y)]
    if k<=2:
        for v in d:ck(v,z)
    if k==3:
        for j,v in enumerate(d):ck(v,d[1]*source[j])
    if k==4:
        Bv.append([d[0],d[1]])
        for j,v in enumerate(d):ck(g[j]*v,g[0]*d[0]*lp(y[j])+g[1]*d[1]*ls(y[j]))
    if k==5:
        v=sum(g[j]*d[j]*prod((y[4]-v)/(y[j]-v)for t0,v in enumerate(y[:4])if t0!=j)for j in range(4))
        ck(g[4]*d[4],v)
assert any(0 not in det([y,x])for y,x in combinations(Bv,2))
print("literal rough cubic and exactly rank-two fourth profile, shifted common root 13/20")
print("actual s/u/t donor rank 3",det([don[1],don[2],don[3]]).str(13,radius=False))
print("strict original eight-row first fifth prefix; all 62 actual original words verified at p,s,u,t,r")
