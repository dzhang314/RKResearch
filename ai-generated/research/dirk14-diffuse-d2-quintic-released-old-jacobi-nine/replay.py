#!/usr/bin/env python3
"""Two outward common-root proofs and all nine literal original row comparisons."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb,arb_mat,arb_poly,ctx
from headpoly import dot,ev,fit,loc,solve
from scalar_third import scalar,arm6,ell4
R=Path(__file__).resolve().parents[1]
pre=R/"dirk14-diffuse-d2-quintic-nonzero-shift-scalar"
m=pre/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="bdd28e8deb1fe718493c5ccf6155385f519a8ba8676f39cf3ad67a0ce7a1b18d"
for L in m.read_text().splitlines():
    h,n=L.split(maxsplit=1);assert sha256((pre/n).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as o:
    P0=runpy.run_path(str(pre/"replay.py"))
assert o.getvalue()==(pre/"expected.txt").read_text()
D,b,nz,sn=(P0[x]for x in ("D","b","nz","sn"))
ctx.dps=225
I,Z=b(1),b(0)
def near(x):assert 0 in x and abs(x)<b("1e-28"),x
def cert(f,c,B,r,cap):
    n=len(c);B=arb_mat([list(map(b,row))for row in B]);nz(B.det())
    rx=b(r);p=[arb(v,r)for v in c]
    j=arb_mat([a.d[:n]for a in f(*[D(x,[b(int(k==i))for k in range(4)])for i,x in enumerate(p)])])
    T=arb_mat([[b(int(i==k))for k in range(n)]for i in range(n)])-B*j
    s=b(cap)
    assert all(sum((abs(T[i,k])for k in range(n)),Z)<s for i in range(n))
    dd=B*arb_mat([[u.x]for u in f(*map(D,c))])
    assert all(abs(dd[i,0])+rx*s<rx for i in range(n))
    return p
cf=P0["cf"]
FC=lambda z,eta,x:scalar(z,eta,x,cf)[0]
sc=[
    "0.50304891312082591118670501786229813919417334904508590751133898879140353050733437",
    "1.4476176380863435281180488209444611919714362906380173400594831309581089113632501",
    "0.93074386474615422078852106330930385443108553683015029370319279067405767062878962",
]
sb=[
    ["0",".0003189559590750568384083751750630433932970610",".00000002606312109196024216197979582680566447221064"],
    [".0001105549339476763046887131852886121174563074",".0011909822769691725304343485247502775647164161",".00000009731975346389926680007570944175263838956216"],
    [".00007108115000950178459124327947527360504634964",".0001543085801816756707084761657574277899407752","-.00000000005373098847770449625597672846193712569642716"],
]
z,eta,X9=cert(FC,sc,sb,"1e-74","1e-23")
ff,(y,t,lam,co,G,L)=scalar(*map(D,(z,eta,X9)),cf)
for q in ff:near(q.x)
y,t,lam=y.x,t.x,lam.x
co=[q.x for q in co]
G=[tuple(q.x for q in row)for row in G];L=[q.x for q in L]
K=arb_poly(co)
Q=K*(I/nz(co[-1]))
def iso(lo,hi):
    l,r=F(lo),F(hi);k=sn(Q(b(l)));assert sn(Q(b(r)))==-k
    while r-l>F("1e-64"):
        m=(l+r)/2;s=Q(b(m))
        if 0 in s:
            assert r-l<F("1e-54")
            break
        if sn(s)==k:l=m
        else:r=m
    w=arb(str((l+r)/2),str((r-l)/2));nz(Q.derivative()(w));return w
XA=iso(".07632",".07635")
X10=iso(".26485",".26489")
XB=iso(".53004",".53009")
X11=iso(".77669",".77673")
for q in [I,X9]:near(Q(q));nz(Q.derivative()(q))
assert b("1.44760")<eta<b("1.44764") and b(".50304")<z<b(".50306")
A3=arb_mat([[lam*m+e,k,-L[i]]for i,(m,f,c,e,k) in enumerate(G[:3])])
assert b("2.48")<abs(A3.det())<b("2.49")
V=arb_mat([[lam*f-c]for m,f,c,e,k in G[:3]])
a=A3.inv()*V;ga,be,mu=[nz(a[i,0])for i in range(3)]
def rem(k,la4):
    m,f,c,e,k0=G[k]
    return ga*(lam*m+e)+be*k0+c-lam*f-mu*la4
for k in range(4):near(rem(k,L[k]))
l4=rem(4,Z)/mu;near(rem(4,l4))
assert b(".01323")<l4<b(".01325")
assert b(".07334")<ga<b(".07335") and b("1.5857")<be<b("1.5859")
la8=-(2*z+1)*(4*z-1)/((z-1)*(8*z+1))
piv=[t,y,y-t,z,z-1,4*z-1,z+2,z+1,4*z+5,2*z+1,5*z+1,8*z+1,la8,lam]
for q in piv:nz(q)
D5=arb_mat([[m,-f,e,k,-(L[i]if i<4 else l4)]for i,(m,f,c,e,k) in enumerate(G)])
nz(D5.det())
print("Outward scalar contraction pays the true ninth parameter, both kernel root equations, four simple remaining real roots and every original ninth linear pivot.")
n=lambda u,v:loc(D(z),u,v,D,arm6(u,D(z),D(l4),D))[0]
hc=[
    "0.092733870250128719091888208203024653228259833899466758262071738002440728157039673",
    "0.16953540831396941668790438820750204275355815810636826124057417081084314110277253",
]
hb=[
    ["8247.21814234380544960880262005857303071752","98.09549593257717282715595226421655038890342"],
    ["-2362.25880042036312631958402486228440664555","-31.7908883003036215294990019668423189400049"],
]
u,g=cert(n,hc,hb,"1e-51","1e-19")
d=arm6(u,z,l4,b);assert b("-.15172")<d<b("-.15171")
rr,(_,_,ys,Phi,M,c,P,G0,H,S,A,pivs,r7)=loc(z,u,g,b,d)
near(ell4(Phi,z)-l4)
for q in [*rr,r7,S[5]]:near(q)
assert b(".368")<pivs[0]<b(".369") and b(".0238")<pivs[1]<b(".0241")
root=-P[2][0]/nz(P[2][1]);assert abs(ev(S,root))>b(".000010")
assert b(".09273")<u<b(".09274") and b(".16953")<g<b(".16954")
ct=t/nz(ev(M,t)-la8*ev(Phi,t))
cy=y/nz(ev(M,y)-lam*ev(Phi,y))
bt=nz(be*cy*nz(ev(Phi,y))/(ct*nz(ev(Phi,t))))
assert abs(ct-ev(fit(ys,c),t))>b(".0001")
target=lambda j,k,h:k**(j+1)/(j+1)+h*ev(P[j],k)
A.append(solve(ys,[target(j,t,ct)for j in range(7)])+[Z])
A.append(solve(ys,[target(j,y,cy)-bt*t**j-ga*y**j for j in range(7)])+[bt,ga])
ys.extend([t,y]);c.extend([ct,cy])
assert A[7][7]==0
print("Outward causal head contraction, true sixth Laurent attachment and live low fourth/fifth/sixth/seventh pivots paid.")
N=[eta*x for x in ys]
extra=[I,XA,XB,X10,X11]
xx=[*N,*extra]
assert len(xx)==14
for i,x in enumerate(xx):
    for v in xx[:i]:assert abs(x-v)>b(".05")
hull=P0["hull"];L=hull(xx)
II=[nz(hull([x for j,x in enumerate(xx)if j!=i]).integral()(1))for i in range(14)]
ww=[h/nz(L.derivative()(x))for h,x in zip(II,xx)]
r=(2*z+1)/(8*z+1);theta=eta/nz(r*co[-1])
for i,x in enumerate(ys[1:],1):
    m=ev(M,x)-(la8*ev(Phi,x)if i==7 else lam*ev(Phi,x)if i==8 else Z)
    near(II[i]-theta*eta**5*m)
for j in range(14):near(sum((w*x**j for w,x in zip(ww,xx)),Z)-I/(j+1))
q15=sum((w*x**14 for w,x in zip(ww,xx)),Z)-I/15
nz(q15);near(q15+L.integral()(1))
w=ww[:9]
raw=[[eta*w[i]*a/w[j]for j,a in enumerate(row)]+[Z]*(8-i)for i,row in enumerate(A)]
assert all(a==0 for i,row in enumerate(raw)for a in row[i+1:])
Ac=lambda v:[dot(row,v)/eta for row in raw]
def arr(p):return [wi*ci*ev(p,x)for wi,ci,x in zip(w,c,ys)]
def same(v,u):
    assert len(v)==len(u)
    for a,b in zip(v,u):near(a-b)
for j in range(7):same(Ac([wi*x**j for wi,x in zip(w,ys)]),[wi*target(j,x,ci)for wi,x,ci in zip(w,ys,c)])
same(Ac(arr(P[2])),[h+g/2 for h,g in zip(arr(H),arr(P[2]))])
same(Ac(arr([Z,*P[2]])),arr(S[:4]))
for q,k in [(P[2],3),([Z,*P[2]],3),(H,3),(P[3],3)]+[([Z]*j+[I],4)for j in range(4)]:
    a=Ac(arr(q));near(a[0])
    p=fit(ys[1:],[v/(b0*c0)for v,b0,c0 in zip(a[1:],w[1:],c[1:])])
    for j in range(k+1,8):near(p[j])
print("All 14 true signed live scalar weights and ordinary scalar moments, strict next scalar failure; all 63 original scalar and eight weighted grade-action families on the nine literal raw rows.")
s=1-XB;a=(1-XA)/s
jold=P0["o"]
rawold=jold["old_poly"](a)(s);nz(rawold)
# No equation old_poly(a)(s)=0 is used or inferred on this genuinely changed orientation.
def newz(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return jold["root"](p,"1.457","1.464",n)
o=jold["old_guard"];o=FunctionType(o.__code__,{**o.__globals__,"root":newz})
zold=o(a,s,[X10,X11])
assert b("1.457")<zold<b("1.464")
V=P0["Y"];sig=(V*(V-1)*(V-a))**2
near(sig(a));near(sig.derivative()(a))
for v in [X10,X11]:nz(sig.derivative()((1-v)/s))
print("Original moving old 72/200 literal, rank and restore-divisor guards; older Jacobi matching residual is strictly nonzero, not assumed.")
print("No tenth, extra grade-seven old mark, actual forward restore or full ordinary order-fourteen tableau asserted.")
