#!/usr/bin/env python3
"""A weight-erased shared helper with actual raw and printed low reads."""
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
z,u,t,s,r,q=R
lam=O-s
X=[Z,s,t,z,O,u,r,q]
W=[J(L)for L in card(X)]
assert all(w>bb(".01")for w in W)
Lambda=[w*ev(hull(X[:i]+X[i+1:]),x)for i,(w,x) in enumerate(zip(W,X))]
old_X=[u,t,z]
old_x=[(O-x)/nz(lam)for x in old_X]
fv=lambda y:[rb(F,(pre["t"],),(y,))for F in pre["F"]]
ep=lambda x,y:[rb(p,(pre["u"],pre["t"]),(x,y))for p in pre["eps"]]
Fu,Ft,Fz=[fv(x)for x in old_x]
e01=ep(*old_x[:2])
eta=Fu[1]/nz(Fu[0])
piv=e01[1]-eta*e01[0]
assert abs(piv).lower()>bb("1e-5")
m1=(eta*Ft[0]-Ft[1])/piv
f2=Ft[0]+m1*e01[0]
test(Ft[1]+m1*e01[1]-eta*f2)
assert all(0 not in w for w in (eta,m1,f2))
Ls,Lt,Lu,Lone=Z,Lambda[2]*f2,Lambda[5]*Fu[0],Z
K=lambda x:x*(x-r)*(x-q)
tr,zr=t/s,z/s
assert bb(".64")<tr<bb(".67")
assert bb(".10")<zr<bb(".12")
ht0=tr**3*(2-tr)*(zr-1)/(12*nz(tr-bb("1/2"))*nz(zr-tr))
H1=s**3/6
R0=6*ht0*K(s)/nz(K(t))
b=(R0*Lt-Ls)/nz(R0-1)
assert bb(".00009154")<b<bb(".00009156")
LL=[Ls,Lt,Lone,Lu]
assert min(abs(b-l).lower()for l in LL)>bb("9e-5")
hh=[H1*K(x)*(b-Ls)/(nz(K(s))*nz(b-l))for x,l in zip([s,t,O,u],LL)]
test(hh[1]-s**3*ht0)
Fz0=b/nz(Lambda[3])
c0,c1=ep(old_x[0],old_x[2]),ep(old_x[1],old_x[2])
di=c0[0]*c1[1]-c0[1]*c1[0]
assert abs(di).lower()>bb(".0025")
aa=pre["solve"](list(zip(c0,c1)),[Fz0-Fz[0],eta*Fz0-Fz[1]])
assert all(0 not in x for x in aa)
r0=pre["m"]
oldc=[lam*bb(v)for v in pre["c"]]+[O-x for x in old_X]
oh=[lam**3*bb(y)for y in pre["h"]]+[Z]*3
og=[lam**5*bb(y)for y in pre["g"]]+[Z]*3
Ar0=[[lam*bb(q)for q in rr]for rr in r0["A"]]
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
        p=phi(tr0)
        for i in ((0,7,9,10,11) if n<=7 else (0,7)):
            test(p[i]-oldc[i]**(n-1)*bb(Q(n,pre["old"]["den"](tr0))))
        cnt+=1
assert cnt==200
d0=[x**3*y for x,y in zip(oldc,oh)]
rho=[x-y**7/7 for x,y in zip(act(Cv(6)),oldc)]
ad=act(d0)
expected=[Fu[0],f2,Fz0]
for i,rv in zip((9,10,11),expected):
    test(rho[i]-lam**7*rv)
    test(ad[i]-lam**7*eta*rv)
V=list(zip(*([Cv(j)for j in range(8)]+[[x**j*y for x,y in zip(oldc,oh)]for j in range(3)]+[og])))
decode=lambda f:pre["solve"](V,f)
assert 0 not in decode(d0)[7]
print("The twelve actual old rows and both reconstructed old prints pass all 200 original low profile checks.")

wn=W[:]
wo=[Z]*12
wo[0]=W[4]/2
wo[7]=W[1]/2
wo[9]=W[5]/2
wo[10]=W[2]/2
wo[11]=W[3]
for i in (1,2,4,5):wn[i]/=2
wn[3]=Z
for j in range(14):
    test(dot(wn,[x**j for x in X])+dot(wo,[(O-c)**j for c in oldc])-O/(j+1))
assert wo[11]>bb(".04") and wn[3]==Z
print("The literal scalar rule exact through thirteen has one genuinely erased new share and a live old share there.")

H=[Z,wn[1]*hh[0],wn[2]*hh[1],bb(Q(1,100)),wn[4]*hh[2],wn[5]*hh[3],Z,Z]
r2=[J(p,t)+p[2]*hh[1]for p in card(X[:3])]
Rr=[[Z],[wn[1]*s/(2*wn[0]),s/2],
    [wn[2]*v/nz(w)for v,w in zip(r2,wn[:3])]]
D=lambda row,i,j:dot(row,[w*x**j for w,x in zip(wn,X)])-wn[i]*X[i]**(j+1)/(j+1)
k1=[dot(row,H)/nz(H[i])for i,row in enumerate(Rr)if i]
k3=[D(row,i,3)/nz(H[i])for i,row in enumerate(Rr)if i]
zrow=[H[3]*p[2]/nz(w)for p,w in zip(card(X[:3]),wn[:3])]
zself=(H[3]*aff([s,t],k1,z)-dot(zrow,H))/nz(H[3])
assert bb("-.698")<zself<bb("-.696")
zrow.append(zself)
Rr.append(zrow)
assert all(0 not in c for c in zrow)
for i,row in enumerate(Rr):
    test(D(row,i,0))
    test(D(row,i,1))
    test(D(row,i,2)-H[i])
    if i:
        test(D(row,i,3)-H[i]*aff([s,t],k3,X[i]))
        test(dot(row,H)-H[i]*aff([s,t],k1,X[i]))
for j in (3,4,5):
    test(D(zrow,3,j)-H[3]*sum(s**i*t**(j-2-i)for i in range(j-1)))
print("Four literal reverse rows pass the original affine reads; the erased helper has nonzero raw quadratic and self.")

ref=lambda c:[sum((a*comb(k,j)*(-1)**j for k,a in enumerate(c) if k>=j),start=Z)
              for j in range(len(c))]
Gpack=[]
Tpack=[]
for full,rat in ((rho,O),(ad,eta)):
    T=ref(decode(full)[:8])
    co=rat*H1*(lam**7*(b-Ls))/nz(K(s))
    Gamma=[]
    for i,(x,w,La) in enumerate(zip(X,wn,Lambda)):
        if i==3:
            test(lam**7*rat*b-La*ev(T,x))
            Gamma.append(co/(nz(H[3])*nz(ev(hull(X[1:3]+X[4:6]),x))))
        else:
            Gamma.append((lam**7*rat*b-La*ev(T,x))/
                        (nz(w)*nz(ev(hull(X[:i]+X[i+1:]),x))))
    assert all(0 not in Gamma[i]for i in range(1,6))
    for j in range(4):test(dot([h*x**j for h,x in zip(H,X)],Gamma))
    for j in range(7):
        test(dot([w*x**j for w,x in zip(wn,X)],Gamma)+J([Z]*j+T))
        test(dot([w*(O-c)**j for w,c in zip(wo,oldc)],full)+
             sum((w*x**j*(ev(T,x)+g)for w,x,g in zip(wn,X,Gamma)),start=Z))
    Tpack.append(T)
    Gpack.append(Gamma)
print("Both prescribed true print residuals pay all seven original moments and all four physical H pads.")
