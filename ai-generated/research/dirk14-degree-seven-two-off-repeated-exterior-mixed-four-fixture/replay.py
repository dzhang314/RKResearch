#!/usr/bin/env python3
"""A mixed nondiffuse H on a repeated off label and one shared printed site."""
import contextlib,io
from functools import lru_cache
from hashlib import sha256
from math import comb,prod
from pathlib import Path
from runpy import run_path
import sympy as S
from flint import arb,ctx

ctx.dps=210
here=Path(__file__).resolve().parent.parent
old=here/"dirk14-degree-seven-nonzero-sixth-scaled-real-clean-bank"
assert sha256((old/"SHA256SUMS").read_bytes()).hexdigest()==(
    "86c02ea0753c65ca29c516ce1499a4f866065ff91263fab6fd1728837184629c")
assert sha256((old/"replay.py").read_bytes()).hexdigest()==(
    "fc77bccf85017025bf43f557b3f591486273f5454e8e56e1d8b9ef2cbd801152")
with contextlib.redirect_stdout(io.StringIO()):
    pre=run_path(str(old/"replay.py"))
ctx.dps=210
Q=S.Rational
Z,O=arb(0),arb(1)
def bb(z):
    z=Q(z)
    return arb(int(z.p))/int(z.q)
def nz(x):
    assert 0 not in x,x
    return x
def test(x):
    assert 0 in x and abs(x).upper()<bb("1e-65"),x
def ev(p,x):
    return sum((a*x**j for j,a in enumerate(p)),start=Z)
def J(p,x=O):
    return sum((a*x**(j+1)/(j+1)for j,a in enumerate(p)),start=Z)
def hull(xs):
    p=[O]
    for x in xs:
        q=[Z]*(len(p)+1)
        for j,a in enumerate(p):
            q[j]-=x*a
            q[j+1]+=a
        p=q
    return p
def card(xs):
    H=[hull(xs[:i]+xs[i+1:])for i in range(len(xs))]
    return [[a/nz(ev(p,x))for a in p]for p,x in zip(H,xs)]
def aff(xs,Y,x):
    return sum((a*ev(L,x)for a,L in zip(Y,card(xs))),start=Z)
def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),start=Z)
def rb(f,variables,xs):
    p,q=S.fraction(S.cancel(f))
    val=lambda z: sum((bb(a)*prod(x**e for x,e in zip(xs,ij))
                       for ij,a in S.Poly(z,*variables).terms()),start=Z)
    return val(p)/nz(val(q))

x=pre["a"]
P=S.Poly(pre["J"],x,domain=S.QQ)
intervals=P.intervals(eps=Q(1,10**115))
assert len(intervals)==6
R=[]
for (lo,hi),mul in intervals:
    assert 0<lo<hi<1 and mul==1 and P.count_roots(lo,hi)==1
    assert P.eval(lo)*P.eval(hi)<0
    R.append(bb((lo+hi)/2)+arb(0,bb((hi-lo)/2).upper()))
assert all(b-a>bb(".12")for a,b in zip(R,R[1:]))



q,s,v,a,p,r=R
lam=O-a
Xn=[Z,p,s,a,O,v,r]
X=[Z,p,s,a,O,v,r,p]
iN=[0,1,2,3,4,5,6,1]
W=[J(L)for L in card(Xn+[q])]
assert all(w>bb(".01")for w in W)
Cq=[ev(L,q)for L in card(Xn)]
Q8d=[ev(hull((Xn+[q])[:i]+(Xn+[q])[i+1:]),x)
     for i,x in enumerate(Xn+[q])]
old_X=[s,v,q]
old_x=[(O-x)/nz(lam)for x in old_X]
fv=lambda y:[rb(F,(pre["t"],),(y,))for F in pre["F"]]
ep=lambda x,y:[rb(f,(pre["u"],pre["t"]),(x,y))for f in pre["eps"]]
Fu,Fv,Fq=[fv(x)for x in old_x]
a0=ep(*old_x[:2])
eta=Fu[1]/nz(Fu[0])
pi=a0[1]-eta*a0[0]
assert abs(pi).lower()>bb("1e-5")
m1=(eta*Fv[0]-Fv[1])/pi
f2=Fv[0]+m1*a0[0]
test(Fv[1]+m1*a0[1]-eta*f2)
b0=W[2]*Q8d[2]*Fu[0]
assert 0 not in b0
fq=b0/nz(W[7]*Q8d[7])
assert 0 not in fq
e0,e1=ep(old_x[0],old_x[2]),ep(old_x[1],old_x[2])
dd=e0[0]*e1[1]-e0[1]*e1[0]
assert abs(dd).lower()>bb(".0025")
aa=pre["solve"](list(zip(e0,e1)),[fq-Fq[0],eta*fq-Fq[1]])
assert all(0 not in t0 for t0 in aa)
r_old=pre["m"]
oldc=[lam*bb(v)for v in pre["c"]]+[O-x for x in old_X]
oh=[lam**3*bb(y)for y in pre["h"]]+[Z]*3
og=[lam**5*bb(y)for y in pre["g"]]+[Z]*3
Ar0=[[lam*bb(q)for q in rr]for rr in r_old["A"]]
Ar0 += [[lam*v for v in rr]for rr in (
    pre["clean"](old_x[0],[],[]),
    pre["clean"](old_x[1],old_x[:1],[m1]),
    pre["clean"](old_x[2],old_x[:2],aa))]
assert all(len(row)==i+1 for i,row in enumerate(Ar0))
assert min(abs(y-x).lower()for i,x in enumerate(oldc)for y in oldc[:i])>bb(".022")
act=lambda v:[dot(row,v)for row in Ar0]
Cv=lambda j:[x**j for x in oldc]
for j in range(6):
    for i in (0,7,9,10,11):
        test(act(Cv(j))[i]-oldc[i]**(j+1)/(j+1))
for v0 in (oh,[x*y for x,y in zip(oldc,oh)],[x*x*y for x,y in zip(oldc,oh)],og):
    for i in (0,7,9,10,11):
        test(act(v0)[i])
@lru_cache(None)
def phi(tr):
    if not tr:return (O,)*12
    return tuple(prod(v,start=O)for v in zip(*(act(phi(u))for u in tr)))
cnt=0
for n in range(1,9):
    for tr0 in pre["old"]["trees"](n):
        prof=phi(tr0)
        for i in ((0,7,9,10,11) if n<=7 else (0,7)):
            test(prof[i]-oldc[i]**(n-1)*bb(Q(n,pre["old"]["den"](tr0))))
        cnt+=1
assert cnt==200
d0=[x**3*y for x,y in zip(oldc,oh)]
rho=[x-y**7/7 for x,y in zip(act(Cv(6)),oldc)]
ad=act(d0)
expected=[Fu[0],f2,fq]
for i,rv in zip((9,10,11),expected):
    test(rho[i]-lam**7*rv)
    test(ad[i]-lam**7*eta*rv)
V=list(zip(*([Cv(j)for j in range(8)]+[[x**j*y for x,y in zip(oldc,oh)]for j in range(3)]+[og])))
decode=lambda f:pre["solve"](V,f)
assert 0 not in decode(d0)[7]
print("Twelve actual old rows, their prescribed two high prints, and all 200 original low profile checks.")




wn=[W[0],W[1]/2,W[2]/2,W[3]/2,W[4]/2,W[5]/2,W[6],W[1]/2]
wo=[Z]*12
wo[0]=W[4]/2
wo[7]=W[3]/2
wo[9]=W[2]/2
wo[10]=W[5]/2
wo[11]=W[7]
assert all(w>bb(".008")for w in wn)
for j in range(14):
    test(dot(wn,[x**j for x in X])+dot(wo,[(O-c)**j for c in oldc])-O/(j+1))
print("Degree-thirteen scalar rule with two live off copies and the actual old-only printed node.")

def crow(X,x,d):
    return [J(L,x)+sum((L[i]*c for i,c in d.items()),start=Z)for L in card(X)]
r3=crow(X[:4],a,{})
hp=p**3/6
hs=-r3[1]*hp/nz(r3[2])
assert 0 not in hs and 0 not in r3[1]
r2=crow(X[:3],s,{2:hs})
hvals=[Z,hp,hs,Z,Z,Z,Z,-hp]
H=[w*h for w,h in zip(wn,hvals)]
A=[[Z],[p/2,p/2],r2,r3]
M=[[wn[i]*a/nz(w)for a,w in zip(row,wn)]for i,row in enumerate(A)]
D=lambda row,i,j:dot(row,[w*x**j for w,x in zip(wn,X)])-wn[i]*X[i]**(j+1)/(j+1)
k3=[D(M[i],i,3)/nz(H[i])for i in (1,2)]
G0=[dot(L,H)for L in M]
G=G0+[Z,Z,Z,-G0[1]]
assert 0 not in G0[2]/H[2]-G0[1]/H[1]
U0=[dot(L,[h*x for h,x in zip(H,X)])for L in M]
assert 0 not in U0[3]
test(U0[3]-wn[3]*(p-s)*r3[1]*hp)
for i,row in enumerate(M):
    test(D(row,i,0))
    test(D(row,i,1))
    test(D(row,i,2)-H[i])
    test(D(row,i,3)-H[i]*aff([p,s],k3,X[i]))
    test(dot(row,H)-G[i])
test(H[1]+H[7]);test(G[1]+G[7])
print("Four actual reverse rows give a mixed nonzero H, independent actual MH, and a live centered t read.")

ref=lambda c:[sum((a*comb(k,j)*(-1)**j for k,a in enumerate(c) if k>=j),start=Z)
              for j in range(len(c))]
Tpack=[];Gpack=[]
for full,rat in ((rho,O),(ad,eta)):
    T=ref(decode(full)[:8])
    pools=[-w*ev(T,x)-W[7]*ev(T,q)*L for w,x,L in zip(W,Xn,Cq)]
    gam=[pools[ic]/(W[ic]if ic==1 else nz(wn[i]))for i,ic in enumerate(iN)]
    test(gam[1]-gam[7]);test(gam[2])
    assert all(0 not in gam[i]for i in (3,4,5))
    for j in range(4):test(dot([h*x**j for h,x in zip(H,X)],gam))
    for j in range(3):test(dot([h*x**j for h,x in zip(G,X)],gam))
    for j in range(7):
        test(dot([w*x**j for w,x in zip(wn,X)],gam)+J([Z]*j+T))
        test(dot([w*(O-c)**j for w,c in zip(wo,oldc)],full)+
             sum((w*x**j*(ev(T,x)+g)for w,x,g in zip(wn,X,gam)),start=Z))
    Tpack.append(T);Gpack.append(gam)
Q3=[a,O,v]
dq3=[ev(hull(Q3[:i]+Q3[i+1:]),x)for i,x in enumerate(Q3)]
c0=U0[3]*Gpack[0][3]*dq3[0]
U=U0+[c0/(nz(g*d))for g,d in zip(Gpack[0][4:6],dq3[1:])]+[Z,-U0[1]]
for Gm in Gpack:
    for j in range(2):test(dot([w*x**j for w,x in zip(U,X)],Gm))
assert 0 not in D(M[3],3,4)
print("Both true print moment systems pay H, MH, and the actual centered successor's cofactor pads.")
