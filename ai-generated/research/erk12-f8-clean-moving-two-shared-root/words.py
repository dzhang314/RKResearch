"""Independent word reconstruction on the literal original prefix."""
from itertools import product
from math import prod
from physical import *

Araw=[[],[a],[b-L0[2][1],L0[2][1]],p1,srow,urow+[beta],p2+[2*g,2*k],trow,rrow]
c=[z,a,b,o,s,u,o,t,r]
assert all(len(row)==i for i,row in enumerate(Araw))
def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),z)
def eq(a,b):
    x=a-b
    assert 0 in x and abs(x)<aQ("1e-40")
for i,row in enumerate(Araw):
    eq(sum(row,z),c[i])

W={"":([o]*9,[o])}
for j in range(1,5):
    for v in product("LY",repeat=j):
        U="".join(v)
        wi,f=W[U[1:]]
        if U[0]=="L":
            wi=[dot(row,wi)for row in Araw]
            f=[z]+[v/(k+1)for k,v in enumerate(f)]
        else:
            wi=[a*b for a,b in zip(c,wi)]
            f=[z]+f
        W[U]=(wi,f)
        if j<=3:
            for i in (0,3,4,5,6,7,8):
                eq(wi[i],ev(f,c[i]))
# Independent clean-point decoder for arbitrary genuine fourth words.
Ys=[z,o,t,r]
Dcard=[]
for y in Ys:
    L=poly(x for i,x in enumerate(Ys) if not y is x)
    Dcard.append([a/ev(L,y)for a in L])
def sub(a,b):
    n=max(len(a),len(b))
    return [u-v for u,v in zip(a+[z]*(n-len(a)),b+[z]*(n-len(b)))]
def decode(values):
    return [sum((v*L[k]for v,L in zip(values,Dcard)),z)for k in range(4)]
Gamma=[(g,k,z),(z,z,z),(beta,z,z),(Ts,Tu,z),(Rs,Ru,alpha)]
Lam=[prow[3]/2,srow[3]/2,urow[3]/2,(trow[3]-trow[6])/2,(rrow[3]-rrow[6])/2]
Ypay=[o,s,u,t,r]
for U,(wi,f) in W.items():
    if len(U)!=4:continue
    pool=(wi[3]+wi[6])/2
    sig=sub(f,decode([wi[0],pool,wi[7],wi[8]]))
    a0,b0=solve([[ps[0],ds[0]],[pt,dt]],[ev(sig,o),ev(sig,t)])
    phy=[a0*x+b0*y for x,y in zip([*ps,pt,pr],[*ds,dt,dr])]
    for y,v,pay in zip(Ypay,[pool,wi[4],wi[5],wi[7],wi[8]],phy):
        eq(ev(f,y)-v,pay)
    contrast=wi[3]-wi[6]
    eq(contrast,2*(ev(sig,o)-a0/4+b0/6))
    saw=[ev(sig,y)-q for y,q in zip((s,u,t),phy[1:4])]
    cells=[-J(sig,y)+dot(row,saw)+lam*contrast for y,row,lam in zip(Ypay,Gamma,Lam)]
    for j,co in ((3,cf[3]),(4,g_r)):
        q=sum((cf[i]*cells[i]*prod((Ypay[j]-x)/(Ypay[i]-x) for l,x in enumerate(Ypay[:3])if l!=i)for i in range(3)),z)
        eq(co*cells[j],q)
print("independent original clock/primitive recursion: 14 early lower words, 16 true fourth old deficits, both actual shared S pairings")
