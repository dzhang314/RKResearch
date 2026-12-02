"""Literal rough only in the shifted profile; original fifth prefix audit."""
from shifted6_verify import p,h as H,P0 as Xy,b as mass,g,Q as R,ar,det
from shifted_mesh import fr
from shifted_fifth import solve
from math import prod
mul,lp,nd,ev,ip,J,dv=ar(R)
from shifted_fifth import dot
from itertools import product,combinations
o,z=R(1),R(0)
y=[v/p for v in Xy]
s,u,t,r=y[1:5]
a=y[6]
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
    assert 0 in c0 and abs(c0)<R("1e-46"),c0
assert 0 not in det([don[1],don[2],don[3]])
Gamma=[[e],[]]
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
    Gamma.append(g0)
# Second genuine fifth row and all subsequent rows on independent actual donors.
B=lambda y:y**4/4-y**5/5
YA=[q*q*D0(q)for q in y]
YH=[(q-1)*hh for q,hh in zip(y,Hc)]
R5=[[g[i]*(B(y[i])+dot(gamma,YA[1:])),g[i]*dot(gamma,YH[1:])]
    for i,gamma in enumerate(Gamma[:4])]
def lag4(i,X):return prod((X-q)/(y[i]-q)for j,q in enumerate(y[:4])if j!=i)
for i in range(5,9):
    m=min(i-1,5)
    js=list(range(1,m+1))
    A=[list(v)for v in zip(*[[*don[j],YA[j],YH[j]]for j in js])]
    v=[x-y for x,y in zip(target(i),F(y[i]))]
    v += [sum(R5[j][k]*lag4(j,y[i])for j in range(4))/g[i]-(B(y[i])if k==0 else z)for k in range(2)]
    gam=solve(A[:m],v[:m])
    for row,a0 in zip(A,v):ck(dot(gam,row),a0)
    rhs=[y[i],y[i]**2/2,y[i]**3/3+C*source[i],D*source[i]]
    rhs=[v-dot(gam,[y[j]**k for j in js])if k<3 else v for k,v in enumerate(rhs)]
    d=solve(M,rhs);row=[z]*len(G)
    for j,w in zip((0,1,2,4),d):row[j]=w
    for j,w in zip((3,5,6,7,8),gam):row[j]=w
    G.append(row);Gamma.append(gam)
G.append([1/p]+[z]*(len(G)-1))
G.append([z]*len(G))
cl=[z,a,o,s,o,*y[2:9],1/p,z]
assert len(G)==len(cl)==14
for i,(row,y0)in enumerate(zip(G,cl)):
    assert len(row)==i
    ck(sum(row,z),y0)
pool=lambda v:[(v[2]+v[4])/2,v[3],*v[5:12]]
ord={'':([o]*14,o)}
rho2=[]
for k in range(1,6):
 for U in map("".join,product("LY",repeat=k)):
    v,cf=ord[U[1:]]
    if U[0]=="L":v,cf=[dot(row,v)for row in G],cf/k
    else:v=[xx*w for xx,w in zip(cl,v)]
    ord[U]=v,cf
    e=[a-cf*yy**k for a,yy in zip(pool(v),y)]
    if k<=2:
        for f in e:ck(f,z)
    if k==3:
        for j,v in enumerate(e):ck(v,e[1]*source[j])
    if k==4:
        rho2.append((e[0],e[1]))
        for j,v in enumerate(e):ck(g[j]*v,g[0]*e[0]*lp(y[j])+g[1]*e[1]*ls(y[j]))
    if k==5:
        for i in range(9):ck(g[i]*e[i],sum(g[j]*e[j]*lag4(j,y[i])for j in range(4)))
assert any(0 not in det([y,x])for y,x in combinations(rho2,2))
print("actual first 6 and all later scalar recipients strictly causal; every original grade-4/5 word paid")
print("true shifted cubic and quartic ranks one/two; all 62 original reverse words on nine effective labels")
