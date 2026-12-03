#!/usr/bin/env python3
"""A genuine split printed repeated share in a degree-thirteen Lobatto rule."""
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

q,u,p,a,r0,r1=R
lam=O-a
Xn=[Z,p,a,O,u,r0,r1]
X=[Z,p,a,p,O,u,r0,r1]
iN=[0,1,2,1,3,4,5,6]
W=[J(L)for L in card(Xn+[q])]
assert all(w>bb(".01")for w in W)
La=[ev(L,q)for L in card(Xn)]
Bsh=[p,a,O,u]
q4=[ev(hull(Bsh[:i]+Bsh[i+1:]),x)for i,x in enumerate(Bsh)]
assert all(0 not in x for x in q4)
old_X=[u,p,q]
old_x=[(O-x)/nz(lam)for x in old_X]
fv=lambda y:[rb(F,(pre["t"],),(y,))for F in pre["F"]]
ep=lambda x,y:[rb(p,(pre["u"],pre["t"]),(x,y))for p in pre["eps"]]
Fu,Fp,Fq=[fv(x)for x in old_x]
e01=ep(*old_x[:2])
eta=Fu[1]/nz(Fu[0])
piv=e01[1]-eta*e01[0]
assert abs(piv).lower()>bb("1e-5")
m1=(eta*Fp[0]-Fp[1])/piv
f2=Fp[0]+m1*e01[0]
test(Fp[1]+m1*e01[1]-eta*f2)
assert all(0 not in x for x in (eta,m1,f2))
rt=a/p
assert bb("1.52")<rt<bb("1.54")
delta=3*(1-rt)*(2-rt)
beta=p*(bb(Q(3,2))-delta/2)
Cr=(rt**3/(36*nz(rt-1)))*q4[1]
Cp=-(rt-bb(Q(1,2)))*q4[0]/(6*nz(delta))
den=W[7]*(Cp*La[1]-Cr*La[2])
assert 0 not in den
Fq0=-Cp*W[1]*f2/den
assert bb(".9054")<Fq0<bb(".9056")
meas=[Z,f2,Z,Z,Fu[0]]
Gp=[-w*val-W[7]*Fq0*L for w,val,L in zip(W,meas,La)]
test(Cp*Gp[1]-Cr*Gp[2])
assert all(abs(Gp[i]).lower()>bb(".005")for i in (1,2,3,4))
ep0,ep1=ep(old_x[0],old_x[2]),ep(old_x[1],old_x[2])
di=ep0[0]*ep1[1]-ep0[1]*ep1[0]
assert abs(di).lower()>bb(".0025")
aa=pre["solve"](list(zip(ep0,ep1)),[Fq0-Fq[0],eta*Fq0-Fq[1]])
assert all(0 not in x for x in aa)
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
expected=[Fu[0],f2,Fq0]
for i,rv in zip((9,10,11),expected):
    test(rho[i]-lam**7*rv)
    test(ad[i]-lam**7*eta*rv)
V=list(zip(*([Cv(j)for j in range(8)]+[[x**j*y for x,y in zip(oldc,oh)]for j in range(3)]+[og])))
decode=lambda f:pre["solve"](V,f)
assert 0 not in decode(d0)[7]
print("Twelve actual old rows, their prescribed two high prints, and all 200 original low profile checks.")


wn=[W[0],W[1]/4,W[2]/2,W[1]/4,W[3]/2,W[4]/2,W[5],W[6]]
wo=[Z]*12
wo[0]=W[3]/2
wo[7]=W[2]/2
wo[9]=W[4]/2
wo[10]=W[1]/2
wo[11]=W[7]
assert all(w>bb(".008")for w in wn)
for j in range(14):
    test(dot(wn,[x**j for x in X])+dot(wo,[(O-c)**j for c in oldc])-O/(j+1))
print("Degree-thirteen scalar rule on the original physical weights, with both copies of the repeated print individually live.")

h1,h2=p**3/6,p**3/5
assert 0 not in h2-h1
H=[Z,wn[1]*h1,Z,wn[3]*h2,Z,Z,Z,Z]
rp=[J(L,a)for L in card(X[:3])]
rb0=[J(L,p)+h2*L[2]for L in card(X[:3])]
gb=p**4*(bb(Q(1,10))+(rt-bb(Q(1,2)))*(bb(Q(1,5))-bb(Q(1,6)))/delta)
retap=(gb-h1*rb0[1])/nz(h2-h1)
assert bb("-.563")<retap/p<bb("-.562")
A=[[Z],[p/2,p/2],rp,[rb0[0],rb0[1]-retap,rb0[2],retap]]
assert 0 not in A[3][1] and 0 not in A[3][2]
M=[[wn[i]*a/nz(w)for a,w in zip(L,wn)]for i,L in enumerate(A)]
D=lambda row,i,j:dot(row,[w*x**j for w,x in zip(wn,X)])-wn[i]*X[i]**(j+1)/(j+1)
G0=[dot(row,H)for row in M]
for i,L in enumerate(M):
    test(D(L,i,0))
    test(D(L,i,1))
    test(D(L,i,2)-H[i])
    test(D(L,i,3)-beta*H[i]-delta*G0[i])
test(G0[2]/wn[2]-p**4*rt**3/(36*(rt-1)))
test(G0[3]/wn[3]-gb)
print("Four literal reverse rows pay the true quadratic and original cubic flags; the repeated heights and actual physical rows differ.")

ref=lambda c:[sum((a*comb(k,j)*(-1)**j for k,a in enumerate(c) if k>=j),start=Z)
              for j in range(len(c))]
Gpack=[]
Tpack=[]
for full,rat in ((rho,O),(ad,eta)):
    T=ref(decode(full)[:8])
    wp=[-w*ev(T,x)-W[7]*ev(T,q)*L for w,x,L in zip(W,Xn,La)]
    test(wp[1]-lam**7*rat*Gp[1])
    test(wp[2]-lam**7*rat*Gp[2])
    xx1=wp[1]*h2/nz(h2-h1)
    xx2=-wp[1]*h1/nz(h2-h1)
    Gm=[(wp[j] if i not in (1,3) else (xx1 if i==1 else xx2))/nz(w)
        for i,(w,j) in enumerate(zip(wn,iN))]
    assert all(0 not in Gm[i]for i in range(1,6))
    for j in range(4):test(dot([h*x**j for h,x in zip(H,X)],Gm))
    for j in range(7):
        test(dot([w*x**j for w,x in zip(wn,X)],Gm)+J([Z]*j+T))
        test(dot([w*(O-c)**j for w,c in zip(wo,oldc)],full)+
             sum((w*x**j*(ev(T,x)+g)for w,x,g in zip(wn,X,Gm)),start=Z))
    Tpack.append(T)
    Gpack.append(Gm)
co=q4[1]*Gm[2]*G0[2]
test(q4[0]*(Gm[1]*G0[1]+Gm[3]*G0[3])-co)
assert 0 not in co
G=G0+[co/(nz(q4[i])*nz(Gm[j]))for i,j in ((2,4),(3,5))]+[Z,Z]
for gamma in Gpack:
    for j in range(3):
        test(dot([g*x**j for g,x in zip(G,X)],gamma))
print("Both original printed moments and all H and cofactor MH clock pads pass with the actual split values.")
