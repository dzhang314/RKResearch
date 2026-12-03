#!/usr/bin/env python3
"""Exact moving Cauchy old print zeros and nine-site physical scalar rule."""
from functools import lru_cache
from itertools import permutations
from math import comb,prod
from pathlib import Path
from runpy import run_path
from hashlib import sha256
import sympy as S
from flint import arb,ctx
here=Path(__file__).resolve().parent.parent
for name,wanted in (
    ("dirk14-degree-seven-cauchy-pilot-rank-five-old",
     "6277f081395d8d264edcbd411cae826868794c906f09d27806dd57095b504b4d"),
    ("dirk14-degree-seven-half-trapezoid-old",
     "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b"),
):
    fp=here/name
    assert sha256((fp/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (fp/"SHA256SUMS").read_text().splitlines():
        sh,file=line.split("  ")
        assert sha256((fp/file).read_bytes()).hexdigest()==sh
ctx.dps=190
Q=S.Rational
Z,O=arb(0),arb(1)
def bb(x):
    q=Q(x)
    return arb(int(q.p))/int(q.q)
def nz(x):
    assert 0 not in x,x
    return x
def check(x):
    assert 0 in x and abs(x).upper()<bb("1e-50"),x
def dot(a,b):return sum((x*y for x,y in zip(a,b)),start=Z)
def ev(a,x):return sum((u*x**j for j,u in enumerate(a)),start=Z)
def integ(a,x=O):return sum((u*x**(j+1)/(j+1)for j,u in enumerate(a)),start=Z)
def hull(X):
    p=[O]
    for z in X:
        p=[b-z*a for a,b in zip(p+[Z],[Z]+p)]
    return p
def card(X):
    P=[hull(X[:i]+X[i+1:])for i in range(len(X))]
    return [[a/nz(ev(y,x))for a in y]for y,x in zip(P,X,strict=True)]
def matrix(X):return [[x**j for x in X]for j in range(len(X))]
tr=lambda M:[list(row)for row in zip(*M,strict=True)]
def det(M):
    n=len(M)
    out=Z
    for p in permutations(range(n)):
        q=sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))
        out+=(-1)**q*prod(M[i][p[i]]for i in range(n))
    return out
def form(M,k=None):
    m=[list(r)for r in M]
    d=0; ids=list(range(len(m))); piv=[]
    for j in range(len(m[0])):
        rr=[i for i in range(d,len(m))if 0 not in m[i][j]]
        if not rr:continue
        i=max(rr,key=lambda i:abs(m[i][j]).lower())
        m[d],m[i]=m[i],m[d];ids[d],ids[i]=ids[i],ids[d]
        b=nz(m[d][j]);m[d]=[a/b for a in m[d]]
        for i in range(len(m)):
            if i!=d:
                a=m[i][j]
                m[i]=[x-a*y for x,y in zip(m[i],m[d],strict=True)]
        d+=1
        piv.append(j)
        if d==len(m) or d==k:break
    return d,ids,m,piv
def solve(M,R):
    d,_,m,piv=form([L+[a]for L,a in zip(M,R,strict=True)])
    assert d==len(M)==len(M[0]) and piv==list(range(d))
    return [r[-1]for r in m]
def box(lo,hi):
    return bb((lo+hi)/2)+arb(0,bb((hi-lo)/2).upper())
x=S.Symbol("X")
k=S.Symbol("t")
J1=lambda P:S.Poly(P,x).integrate().eval(1)-S.Poly(P,x).integrate().eval(0)
T=(x-1)*(x-k)*(x-Q(2,7))*(x-Q(4,7))*(x-Q(5,7))
q5=S.cancel(J1(x*T)/(J1(T)-T.subs(x,0)/16))
assert S.cancel(q5-(k+10)/(56*k-1))==0
xx0=[S.Integer(0),k,Q(2,7),Q(4,7),Q(5,7),q5,S.Integer(1)]
PX=16-120*x+240*x*x-140*x**3
A0=[]
for i in (1,2):
    c=xx0[i]
    A0.append(S.cancel(PX.subs(x,c)*J1(S.prod(x-v for j,v in enumerate(xx0)if j!=i))/c))
Rnum=k-A0[0]*(xx0[2]-k)/(A0[1]-A0[0])
assert S.cancel(Rnum-2*(1879*k*k-2154*k+374)/(7*(935*k*k-1066*k+186)))==0
J7=S.Poly(S.jacobi(7,1,1,2*x-1),x,domain=S.QQ)
R=[]
for (lo,hi),mul in J7.intervals(eps=Q(1,10**115)):
    assert 0<lo<=hi<1 and mul==1
    if lo<hi:
        assert J7.count_roots(lo,hi)==1 and J7.eval(lo)*J7.eval(hi)<0
    else:
        assert J7.eval(lo)==0
    R.append(box(lo,hi))
assert len(R)==7 and all(b-a>bb(".1")for a,b in zip(R,R[1:]))
za,p0,a0,r0,s0,q0,o0=R
lam=O-a0
u,v,q=[(O-y)/lam for y in (s0,za,q0)]
P0=x*(x-1)*(5*x*x-5*x+1)
P1=x*(x-1)*(14*x**3-21*x*x+9*x-1)
PL=-120*x*(x-1)*(x-Q(1,2))
PV=x**6-x-Q(15,7)*x*(x-1)
pol=(P0,P1,PL,PV)
coef=lambda f:[bb(a)for a in reversed(S.Poly(f,x).all_coeffs())]
C=list(map(coef,pol))
I=[coef(S.integrate(f,(x,0,x)))for f in pol]
H=lambda f,r:sum((f[j]*sum((r**k/(j-k)for k in range(j)),start=Z)
                  for j in range(1,len(f))),start=Z)
E=lambda z:[ev(c,z)for c in C]
J=lambda z:[ev(c,z)for c in I]
U,V,Jv=E(u),E(v),J(v)
def reduced(t):
    r=2*(1879*t*t-2154*t+374)/nz(7*(935*t*t-1066*t+186))
    A=det(tr([E(r),U,V,Jv]))
    H0=[H(f,r)for f in C]
    B=det(tr([H0,U,V,Jv]))
    alpha=B/nz(A)
    FF=[alpha*x-y for x,y in zip(E(r),H0,strict=True)]
    GG=[alpha*y-H(f,r)for y,f in zip(J(r),I,strict=True)]
    return r,A,alpha,FF,GG,det([GG[:2],FF[:2]])

der=lambda f:[j*u for j,u in enumerate(f) if j]
Hdr=lambda f,r:sum((f[j]*sum((i*r**(i-1)/(j-i)for i in range(1,j)),start=Z)
                     for j in range(2,len(f))),start=Z)
def deriv(t):
    r,A,alpha,FF,GG,p0=reduced(t)
    Pr,Qr=2*(1879*t*t-2154*t+374),7*(935*t*t-1066*t+186)
    dPr,dQr=2*(2*1879*t-2154),7*(2*935*t-1066)
    dr=(dPr*Qr-Pr*dQr)/Qr**2
    Er=[ev(der(c),r)for c in C]; Hr=[Hdr(c,r)for c in C]
    da=det(tr([Er,U,V,Jv]))
    db=det(tr([Hr,U,V,Jv]))
    dalpha=(db-alpha*da)/A
    dF=[dalpha*x+alpha*y-z for x,y,z in zip(E(r),Er,Hr,strict=True)]
    dG=[dalpha*x+alpha*ev(der(f),r)-Hdr(f,r)for x,f in zip(J(r),I,strict=True)]
    return dr*(det([dG[:2],FF[:2]])+det([GG[:2],dF[:2]]))

lo,hi=Q(".21361187921"),Q(".21361187922")
Droot=deriv(box(lo,hi))
assert Droot < -bb(100)

rr,aa,al,*_=reduced(box(lo,hi))
assert bb("-.115")<rr<bb("-.113") and aa>bb(".001") and bb("2.58")<al<bb("2.62")
assert reduced(bb(lo))[-1]>bb("1e-10") and reduced(bb(hi))[-1]< -bb("1e-9")
while hi-lo>Q(1,10**94):
    m=(lo+hi)/2
    f=reduced(bb(m))[-1]
    nz(f)
    if f>0:lo=m
    else:hi=m
t=box(lo,hi)
r,lead,alpha,FF,GG,g0=reduced(t)
check(g0)
assert nz(FF[0])
print("Nine-site Lobatto and a strict isolated physical seed bracket pay the projective pilot and shared printed-zero determinant.")
xx=[Z,t,bb(Q(2,7)),bb(Q(4,7)),bb(Q(5,7)),(t+10)/nz(56*t-1),O]
assert all(y-x>bb(".05")for x,y in zip(xx,xx[1:]))
cc=card(xx)
ww=[integ(c)for c in cc]
assert all(0 not in a for a in ww)
check(ww[0]-O/16)
y=[O-z for z in xx]
P=[bb(q)for q in (16,-120,240,-140)]
hh=[Z]+[ev(P,z)for z in xx[1:]]
mu=xx[1]**3/(6*nz(hh[1]))
hh=[mu*q for q in hh]
bary=[O/nz(w*ev(hull(xx[:i]+xx[i+1:]),x)) for i,(w,x) in enumerate(zip(ww,xx,strict=True))]
d0=hh[1]/(xx[1]*bary[1])
d1=hh[2]/(xx[2]*bary[2])
amp=(d1-d0)/(xx[2]-xx[1])
check(r-(xx[1]-d0/nz(amp)))
for h,x,z in zip(hh,xx,bary,strict=True):check(h-amp*x*z*(x-r))
kk=[z*x*y for z,x,y in zip(bary,xx,y,strict=True)]
kk=[k*y[5]**3/(6*nz(kk[5]))for k in kk]
B=[[Z]*7 for _ in range(7)]
target=lambda x,h,i,j:ww[i]*(x[i]**(j+1)/(j+1)+(h[i]if j==2 else Z))
for i in range(4):
    n=min(i+1,3)
    B[i][:n]=solve(matrix(xx[:n]),[target(xx,hh,i,j)for j in range(n)])
for j in range(7):
    piv=list(range(max(4,j),7))
    taps=solve(matrix([y[i]for i in piv]),
               [target(y,kk,j,l)-sum((B[i][j]*y[i]**l for i in range(4)),start=Z)
                for l in range(len(piv))])
    for i,a in zip(piv,taps,strict=True):B[i][j]=a
for j in range(3):
    for i in range(7):
        check(dot(B[i],[x**j for x in xx])-target(xx,hh,i,j))
        check(dot([L[i]for L in B],[x**j for x in y])-target(y,kk,i,j))
check(dot(ww,[h*h for h in hh]))
check(dot(ww,[h*k for h,k in zip(hh,kk,strict=True)]))
A8=[[a/nz(ww[i])for a in L]+[Z]for i,L in enumerate(B)]+[ww+[Z]]
C8=xx+[O]
bb8=ww+[Z]
br=[w/nz(c-r)for c,w in zip(xx,ww,strict=True)]+[Z]
check(dot(br,hh))
check(dot(br,[h*h for h in hh]))
vv=O/nz(alpha+sum(br,start=Z))
eta=[vv*w for w in br]
diag=GG[0]/nz(FF[0])
check(GG[1]-diag*FF[1])
assert nz(diag)
Fpoly=lambda P:alpha*ev(P,r)-H(P,r)
primitives=lambda P:[Z]+[u/(j+1)for j,u in enumerate(P)]
pows=[[Z]*(j)+[O]for j in range(8)]
D4=[[bb(int(j==0)),O,O/(j+1),O/(j+2)]for j in range(6)]
zvec=[vv*(Fpoly(primitives(P))-diag*Fpoly(P))for P in pows[:6]]
g0=solve(D4[:4],zvec[:4])
for L,a in zip(D4,zvec,strict=True):check(dot(L,g0)-a)
B4=[[O]+[Z]*7,[Z]*7+[O],bb8,[a*b for a,b in zip(bb8,C8,strict=True)]]
At=[dot(g0,L)+dot(eta,[A8[j][i]for j in range(8)])-diag*eta[i]
    for i,L in enumerate(tr(B4))]
A9=[row+[Z]for row in A8]+[At+[diag]]
C9=C8+[r]
nu=[-a for a in br]+[O/vv]
B4=[L+[Z]for L in B4]
BB=B4+[nu]
for j,P in enumerate(pows):
    check(dot(nu,[x**j for x in C9])-Fpoly(P))
# Every added row is recovered in actual E0,E1,b,bC,nu and available clean donors.
def rebuild(z,before,fix):
    eps,*rest=fix
    taps,diagonal=rest[:-1],rest[-1]
    assert len(before)==len(taps)
    vec=[z**(j+1)/(j+1)-eps*Fpoly(pows[j])-diagonal*z**j-
         dot(taps,[y**j for y in before])for j in range(6)]
    cf=solve(D4[:4],vec[:4])
    for L,b in zip(D4,vec,strict=True):check(dot(cf,L)-b)
    return [dot(cf,L)+eps*g for L,g in zip(tr(B4),nu,strict=True)]+taps+[diagonal],cf[3]
f1=[FF[:2],U[:2]]
sol1=solve(tr(f1),J(u)[:2])
A10,D1=rebuild(u,[],sol1)
assert nz(D1)
M2=tr([FF,U,V])
assert abs(det(M2[:3])).lower()>bb(".001")
sol2=solve(M2[:3],Jv[:3])
for w0,w1 in zip(M2,Jv,strict=True):check(dot(w0,sol2)-w1)
A11,D2=rebuild(v,[u],sol2)
check(D2)
M3=tr([FF,U,V,E(q)])
assert abs(det(M3)).lower()>bb(".29")
sol3=solve(M3,J(q))
A12,D3=rebuild(q,[u,v],sol3)
check(D3)
CA=C9+[u,v,q]
A=[row[:i+1]for i,row in enumerate(A9)]+[A10,A11,A12]
assert all(len(row)==i+1 for i,row in enumerate(A))
for row,c in zip(A,CA,strict=True):check(sum(row,start=Z)-c)
print("Actual second and final old causal clean tap systems are live and set the two original high print pairs to zero.")

tree=run_path(str(here/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"))
@lru_cache(None)
def phi(t):
    if not t:return [O]*12
    return [prod(row,start=O)for row in zip(*([dot(L,phi(u))for L in A]for u in t))]
F6,F7=[],[]
cnt=0
for n in range(1,9):
    for T in tree["trees"](n):
        VPhi=phi(T)
        cp=[x**(n-1)*bb(Q(n,tree["den"](T)))for x in CA]
        f=[a-b for a,b in zip(VPhi,cp,strict=True)]
        for i in ((0,7,9,10,11)if n<=7 else (0,7)):
            check(f[i])
        if n<=7:
            check(dot(ww,VPhi)-bb(Q(1,tree["den"](T))))
            check(f[8]-dot(eta,f[:8]))
            F7.append(f)
        if n<=6:F6.append(f)
        cnt+=1
assert cnt==200
d,ix,_,_=form(F6,k=4)
assert d==4
F6=[F6[i]for i in ix[:4]]
for F0 in F6:
    for L in BB:check(dot(L,F0[:9]))
h0=[dot(L,[x*x for x in CA])-x**3/3 for L,x in zip(A,CA,strict=True)]
d0=[x**3*y for x,y in zip(CA,h0,strict=True)]
assert form(F6+[d0],k=5)[0]==5
assert form([v[:9]for v in F6+[[x**j*y for x,y in zip(CA,d0,strict=True)]for j in range(3)]],k=7)[0]==7
print("True seven-stage order, actual ninth contrast, and all 200 old rooted profiles with original F6/BP2 rank guards.")
Ac=[[lam*a for a in L]for L in A]
Cphys=[lam*x for x in CA]
F7c=tr([[x**j for x in Cphys]for j in range(8)]+F6)
decode=lambda v:solve(F7c,v)
d0=[lam**6*q for q in d0]
coef=decode(d0)
assert nz(coef[7])
rh0=[dot(L,[x**6 for x in Cphys])-x**7/7 for L,x in zip(Ac,Cphys,strict=True)]
ad0=[dot(L,d0)for L in Ac]
for vp0 in [rh0,ad0]:
    for i in (0,7,10,11):check(vp0[i])
    assert nz(vp0[9])
comb0=ad0[9]/rh0[9]
high=[a-comb0*b for a,b in zip(ad0,rh0,strict=True)]
U0=dot(nu,high)
Q9=[Z,*R,O]
W=[integ(L)for L in card(Q9)]
assert all(w>bb(".01")for w in W)
wn=[W[0],W[1]/2,W[2]*2/5,W[4]*3/7,W[5]/2,W[7],W[2]*3/5,W[4]*4/7]
wo=[Z]*12
wo[0]=W[8]
wo[7]=W[3]
wo[9]=W[5]/2
wo[10]=W[1]/2
wo[11]=W[6]
Xn=[Z,za,p0,r0,s0,o0]
X=Xn+[p0,r0]
assert all(w>bb(".009")for w in wn)
for j in range(16):
    check(dot(wo,[(O-x)**j for x in Cphys])+dot(wn,[x**j for x in X])-O/(j+1))
def reflect(f):
    return [sum((u*comb(k,j)*(-1)**j for k,u in enumerate(f)if k>=j),start=Z)
            for j in range(len(f))]
gammas=[]
for p0 in (rh0,ad0):
    T=reflect(decode(p0)[:8])
    gamma=[-ev(T,x)*(2 if i in (1,4)else 1)for i,x in enumerate(X)]
    check(gamma[1])
    assert nz(gamma[4])
    for j in range(7):
        check(dot([w*(O-x)**j for w,x in zip(wo,Cphys)],p0)+
              dot(wn,[(ev(T,x)+g)*x**j for g,x in zip(gamma,X)]))
        check(dot(wn,[w*x**j for w,x in zip(gamma,X)])+integ([Z]*j+T))
    gammas.append(gamma)
print("All 16 physical scalar moments, both raw off splits, one genuinely zero shared residual, and both original seven printed moments.")
