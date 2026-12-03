#!/usr/bin/env python3
"""Two repeated off pairs and both inherited old-only: exact literal head."""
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




head=here/"dirk14-degree-seven-four-shared-joint-first-off"
assert sha256((head/"SHA256SUMS").read_bytes()).hexdigest()==(
    "f10994f9344115f30af7771bdf7b3baf6eb6d9ac2ba479df392f1828f5efd66e")
assert sha256((head/"deflation.py").read_bytes()).hexdigest()==(
    "23e1f72e41ad50121fe142a0b71b60e0262fca0a1441ece6cf077d54ecd1acfd")
with contextlib.redirect_stdout(io.StringIO()):
    sym=run_path(str(head/"deflation.py"))
ctx.dps=210

w,a,s,v,p,r=R
xyz=[p/s,r/s,v/s]
def coeffs(f,axis,vv):
    res=[Z]*(int(f.degrees()[axis])+1)
    for ex,c in f.to_dict().items():
        ex=tuple(map(int,ex))
        res[ex[axis]]+=bb(str(c))*prod(x**k for i,(x,k) in enumerate(zip(vv,ex))
                                      if i!=axis and k)
    return res
def mval(f,vv):
    return ev(coeffs(f,0,vv),vv[0])
hp=coeffs(sym["cubic"],2,[Z,Z,Z,*xyz])
lo,hi=Q(".29008878"),Q(".29008880")
vlo,vhi=ev(hp,bb(lo)),ev(hp,bb(hi))
assert vlo*vhi<0
Xh=bb((lo+hi)/2)+arb(0,bb((hi-lo)/2).upper())
assert 0 not in ev([j*c for j,c in enumerate(hp) if j],Xh)
sign=1 if vlo>0 else -1
while hi-lo>Q(1,10**93):
    m=(lo+hi)/2
    fm=ev(hp,bb(m))
    nz(fm)
    if fm*sign>0:
        lo=m
    else:
        hi=m
h=bb((lo+hi)/2)+arb(0,bb((hi-lo)/2).upper())
assert bb(".29008879")<h<bb(".29008880")
c,b,l=coeffs(sym["f1"].n,0,[Z,Z,h,*xyz])
dd=b*b-4*l*c
assert dd>bb("1e-8") and 0 not in l
j0=(-b-dd.sqrt())/(2*l)
j1=(-b+dd.sqrt())/(2*l)
if j0>j1:
    j0,j1=j1,j0
assert j0<j1
assert bb(".32873")<j0<bb(".32875") and bb("2.346")<j1<bb("2.347")
other=mval(sym["T0"],[j1,Z,h,*xyz])
assert abs(other).lower()>bb(".007")
assert 0 not in mval(sym["A3"],[j0,Z,h,*xyz])
k=-mval(sym["B3"],[j0,Z,h,*xyz])/mval(sym["A3"],[j0,Z,h,*xyz])
assert bb(".23402")<k<bb(".23404")
for name in ("f1","f2","f3"):
    f=sym[name]
    assert 0 not in mval(f.d,[j0,k,h,*xyz])
    test(mval(f.n,[j0,k,h,*xyz]))
print("A guarded isolated real cubic root, distinct nonzero quadratic branch, and both original fourth numerators.")

Xn=[Z,s,p,r,v,w]
X=Xn+[p,r]
num=Xn+[O,a]
W=[J(L)for L in card(num)]
assert all(x>bb(".01")for x in W)
P5=Xn[1:]
Dp=[ev(hull(P5[:i]+P5[i+1:]),x)for i,x in enumerate(P5)]
assert all(0 not in x for x in Dp)
Hs=[Z,O/6,h,j0,k]
lam=O-a
old_X=[s,w,v]
old_x=[(O-x)/nz(lam)for x in old_X]
fv=lambda y:[rb(F,(pre["t"],),(y,))for F in pre["F"]]
ep=lambda x,y:[rb(f,(pre["u"],pre["t"]),(x,y))for f in pre["eps"]]
Fs,Fw,Fv=[fv(x)for x in old_x]
e01=ep(*old_x[:2])
eta=Fs[1]/nz(Fs[0])
piv=e01[1]-eta*e01[0]
assert 0 not in piv and 0 not in eta
m1=(eta*Fw[0]-Fw[1])/piv
f2=Fw[0]+m1*e01[0]
assert 0 not in f2 and 0 not in m1
test(Fw[1]+m1*e01[1]-eta*f2)
C=-W[1]*lam**7*Fs[0]*s**3*Hs[1]*Dp[0]
f3=-C/nz(W[4]*Dp[3]*s**3*Hs[4]*lam**7)
assert 0 not in C and 0 not in f3
e0,e1=ep(old_x[0],old_x[2]),ep(old_x[1],old_x[2])
dd0=e0[0]*e1[1]-e0[1]*e1[0]
assert 0 not in dd0
aa=pre["solve"](list(zip(e0,e1)),[f3-Fv[0],eta*f3-Fv[1]])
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
assert min(abs(y-x).lower()for i,x in enumerate(oldc)for y in oldc[:i])>bb("1e-5")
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
expected=[Fs[0],f2,f3]
for i,rv in zip((9,10,11),expected):
    test(rho[i]-lam**7*rv)
    test(ad[i]-lam**7*eta*rv)
V=list(zip(*([Cv(j)for j in range(8)]+[[x**j*y for x,y in zip(oldc,oh)]for j in range(3)]+[og])))
decode=lambda f:pre["solve"](V,f)
assert 0 not in decode(d0)[7]
print("Both actual old prints and all 200 original old low profiles replay with the third-old knob restored.")

wn=[W[0],W[1]/2,W[2]*2/5,W[3]*3/7,W[4]/2,W[5]/2,W[2]*3/5,W[3]*4/7]
wo=[Z]*12
wo[0]=W[6]
wo[7]=W[7]
wo[9]=W[1]/2
wo[10]=W[5]/2
wo[11]=W[4]/2
assert all(x>bb(".008")for x in wn)
for j in range(14):
    test(dot(wn,[x**j for x in X])+dot(wo,[(O-c)**j for c in oldc])-O/(j+1))
for i in (0,7):
    test(rho[i]);test(ad[i])
print("All 14 literal scalar moments; both individually live off pairs, both inherited old-only sites.")

qq=[Z,O,*xyz]
row=lambda X,x,d:[J(L,x)+sum((L[i]*f for i,f in d.items()),start=Z)for L in card(X)]
df=lambda row,x,xs,j:dot(row,[z**j for z in xs])-x**(j+1)/(j+1)
r2=row(qq[:3],qq[2],{2:h})
K3=[bb(Q(3,2)),df(r2,qq[2],qq[:3],3)/h]
G1=[O/2,dot(r2,Hs)/h]
r3=row(qq[:4],qq[3],{2:j0,3:j0*aff(qq[1:3],K3,qq[3])})
K4=[bb(Q(9,5)),df(r2,qq[2],qq[:3],4)/h,df(r3,qq[3],qq[:4],4)/j0]
QXH=[a*b for a,b in zip(qq,Hs)]
U1=[O/2,dot(r2,QXH)/h,dot(r3,QXH)/j0]
r4=row(qq,qq[4],{2:k,3:k*aff(qq[1:3],K3,qq[4]),4:k*aff(qq[1:4],K4,qq[4])})
Ar=[[Z],[O/2,O/2],r2,r3,r4]
assert all(len(L)==i+1 for i,L in enumerate(Ar))
assert max(abs(a).upper()for L in Ar for a in L)<bb("1.2")
M=[[s*wn[i]*aa/nz(wj)for aa,wj in zip(L,wn)]for i,L in enumerate(Ar)]
H=[wn[i]*s**3*h0 for i,h0 in enumerate(Hs)]
hw=C/nz(-W[5]*lam**7*f2*Dp[4])
H += [wn[5]*hw,-H[2],-H[3]]
for L,i in zip(M,range(5),strict=True):
    test(dot(L,wn)-wn[i]*X[i])
    test(dot(L,[wj*x for wj,x in zip(wn,X)])-wn[i]*X[i]**2/2)
    test(dot(L,[wj*x**2 for wj,x in zip(wn,X)])-wn[i]*X[i]**3/3-H[i])
G=[H[i]*s*aff(qq[1:3],G1,X[i]/s)for i in range(8)]
U=[H[i]*s**2*aff(qq[1:4],U1,X[i]/s)for i in range(8)]
for i,L in enumerate(M):
    test(dot(L,H)-G[i])
    test(dot(L,[x*y for x,y in zip(X,H)])-U[i])
    test(dot(L,[wj*x**3 for wj,x in zip(wn,X)])-wn[i]*X[i]**4/4-
         H[i]*s*aff(qq[1:3],K3,X[i]/s))
    test(dot(L,[wj*x**4 for wj,x in zip(wn,X)])-wn[i]*X[i]**5/5-
         H[i]*s**2*aff(qq[1:4],K4,X[i]/s))
    lin0=aff(qq[1:3],G1,Z)
    lin1=aff(qq[1:3],G1,O)-lin0
    test(dot(L,G)-s*lin0*G[i]-lin1*U[i])
K5=[df(L,qq[i],qq[:i+1],5)/Hs[i]for i,L in enumerate(Ar)if i]
U2=[dot(L,[x*x*y for x,y in zip(qq,Hs)])/Hs[i]for i,L in enumerate(Ar)if i]
D5=[H[i]*s**3*aff(qq[1:],K5,X[i]/s)for i in range(8)]
V2=[H[i]*s**3*aff(qq[1:],U2,X[i]/s)for i in range(8)]
for i,L in enumerate(M):
    test(dot(L,[wj*x**5 for wj,x in zip(wn,X)])-wn[i]*X[i]**6/6-D5[i])
    test(dot(L,[x*x*y for x,y in zip(X,H)])-V2[i])
print("Five physical reverse rows pay the true affine/quadratic flags, including both independent fourth actions.")

ref=lambda c:[sum((a*comb(k,j)*(-1)**j for k,a in enumerate(c) if k>=j),start=Z)
              for j in range(len(c))]
for full,rat in ((rho,O),(ad,eta)):
    T=ref(decode(full)[:8])
    pools=[-q*ev(T,x)for q,x in zip(W,Xn)]
    assert all(0 not in pools[i]for i in (1,4,5))
    gamma=[pools[i]/nz(wn[i])for i in range(6)]+[Z,Z]
    for i,later in ((2,6),(3,7)):
        assert 0 not in H[i] and 0 not in H[later]
        target=rat*C/Dp[i-1]
        gap=target/nz(H[i])
        gamma[i]=(pools[i]+wn[later]*gap)/nz(wn[i]+wn[later])
        gamma[later]=gamma[i]-gap
        assert 0 not in gap
        test(wn[i]*gamma[i]+wn[later]*gamma[later]-pools[i])
        test(H[i]*gamma[i]+H[later]*gamma[later]-target)
        test(H[i]+H[later])
        for V0 in (G,U,D5,V2):
            test(V0[i]+V0[later])
    for i in (1,4,5):
        test(H[i]*gamma[i]*Dp[i-1]-rat*C)
    for j in range(7):
        test(dot([w*x**j for w,x in zip(wn,X)],gamma)+J([Z]*j+T))
        test(dot([w*(O-c)**j for w,c in zip(wo,oldc)],full)+
             sum((w*x**j*(ev(T,x)+g)for w,x,g in zip(wn,X,gamma)),start=Z))
    for V0,d in ((H,3),(G,2),(U,1),(D5,0),(V2,0)):
        for j in range(d+1):
            test(dot([z*x**j for z,x in zip(V0,X)],gamma))
print("Both true seven-moment printed systems and both raw pair cofactor equations, with two nonzero split gaps.")
