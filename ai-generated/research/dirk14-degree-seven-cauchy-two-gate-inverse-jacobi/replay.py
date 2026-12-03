#!/usr/bin/env python3
"""Exact Cauchy two-gate inverse Jacobi attachment, without a reverse fit."""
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
    ("dirk14-degree-seven-cauchy-nine-site-shared-printed-zero",
     "ffab8b52e6e62e7ad97c55df4a3917003cc8b09734252b060ec651a51eaabee7"),
    ("dirk14-degree-seven-cauchy-two-gate-shape-rank",
     "d86aba335cbe91c039c2d302d8a23aae676e3ffb3962aa95294560ea4914d16a"),
    ("dirk14-degree-seven-half-trapezoid-old",
     "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b"),
):
    fp=here/name
    assert sha256((fp/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (fp/"SHA256SUMS").read_text().splitlines():
        sha,file=line.split("  ")
        assert sha256((fp/file).read_bytes()).hexdigest()==sha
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
der=lambda f:[j*u for j,u in enumerate(f)if j]
E=lambda z:[ev(c,z)for c in C]
J=lambda z:[ev(c,z)for c in I]
dE=lambda z:[ev(der(c),z)for c in C]
dJ=lambda z:[ev(der(c),z)for c in I]
ts=Q(21361,100000)
t=bb(ts)
rs=2*(1879*ts**2-2154*ts+374)/(7*(935*ts**2-1066*ts+186))
r=bb(rs)
H0=[H(f,r)for f in C]
JH=[H(f,r)for f in I]
Ea,Ja=E(r),J(r)
pa=det([Ja[:2],Ea[:2]])
pb=-det([Ja[:2],H0[:2]])-det([JH[:2],Ea[:2]])
pc=det([JH[:2],H0[:2]])
D=pb**2-4*pa*pc
assert D>bb("1e-10")
a0,a1=[(-pb+s*D.sqrt())/nz(2*pa)for s in (-1,1)]
cand=[A for A in (a0,a1)if bb("2.71")<A<bb("2.72")]
assert len(cand)==1
alpha=cand[0]
FF=[alpha*x-y for x,y in zip(Ea,H0,strict=True)]
GG=[alpha*x-y for x,y in zip(Ja,JH,strict=True)]
sigma=GG[0]/nz(FF[0])
Wt=[b-sigma*a for a,b in zip(FF,GG,strict=True)]
check(Wt[1])
# These entries are exactly zero by the defining quadratic and ratio,
# and the first two are set to zero to avoid interval cancellation.
Wt[0]=Wt[1]=Z
def isolate(f,d,a,b,digits=83):
    lo,hi=Q(a),Q(b)
    sg=O if nz(f(bb(lo)))>0 else -O
    assert sg*f(bb(hi))<0
    dv=nz(d(box(lo,hi)))
    while hi-lo>Q(1,10**digits):
        m=(lo+hi)/2
        if sg*nz(f(bb(m)))>0:lo=m
        else:hi=m
    return box(lo,hi),dv
def first(x):
    return det(tr([FF,E(x),Wt,J(x)]))
def dfirst(x):
    return det(tr([FF,dE(x),Wt,J(x)]))+det(tr([FF,E(x),Wt,dJ(x)]))

def true_quartic_branch():
    k=S.Symbol("alpha")
    Hs=lambda f:S.Poly(f-f.subs(x,rs),x).exquo(S.Poly(x-rs,x)).integrate().eval(1)
    Jq=lambda f:S.Poly(f,x).integrate().as_expr()
    Fq=lambda f:S.expand(k*f.subs(x,rs)-Hs(f))
    E=[Fq(f)for f in pol]; J=[Fq(Jq(f))for f in pol]
    q0,q1,q2=S.Poly(J[0]*E[1]-J[1]*E[0],k).all_coeffs()
    discr=q1*q1-4*q0*q2
    assert discr>0
    al=(-q1+S.sqrt(discr))/(2*q0)
    K=S.QQ.algebraic_field(S.sqrt(discr))
    cv=lambda q:K.from_sympy(q.subs(k,al))
    fs,js=list(map(cv,E)),list(map(cv,J))
    assert js[0]*fs[1]-js[1]*fs[0]==K.zero
    W=[K.zero,K.zero,fs[0]*js[2]-js[0]*fs[2],fs[0]*js[3]-js[0]*fs[3]]
    poly=lambda f:S.Poly(f,x,domain=K)
    xa=poly(x)
    C0=[[poly(K.to_sympy(F)),poly(e),poly(K.to_sympy(z)),poly(Jq(e))]
        for F,e,z in zip(fs,pol,W,strict=True)]
    R=sum(((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))*
           prod(C0[i][p[i]]for i in range(4))for p in permutations(range(4))),
          start=poly(0))
    P=R.exquo(xa**4*(xa-1)**4)
    factors=P.factor_list()[1]
    assert len(factors)==1 and factors[0][0].degree()==factors[0][1]==2
    d5,dd0,ee0=factors[0][0].all_coeffs()
    sqrtQ=bb(discr).sqrt()
    def bend(q):
        out=Z
        for a in K.from_sympy(q).to_list():out=out*sqrtQ+bb(str(a))
        return out
    check(bend(al)-alpha)
    A,B,C=list(map(bend,[d5,dd0,ee0]))
    Dd=B*B-4*A*C
    assert Dd>0 and 0 not in A
    roots=[(-B+s*Dd.sqrt())/(2*A)for s in (-1,1)]
    assert roots[0]<0 and bb(".55467062")<roots[1]<bb(".55467064")
    return roots[1]
u=true_quartic_branch()
check(first(u))

U=E(u)
def second(x):
    return det(tr([FF,U,E(x),J(x)]))
def dsecond(x):
    return det(tr([FF,U,dE(x),J(x)]))+det(tr([FF,U,E(x),dJ(x)]))
v,dv=isolate(second,dsecond,"4.0684993585","4.0684993587",125)
V,Jv=E(v),J(v)
assert u>0 and v>0 and 0 not in u-O and 0 not in v-O and 0 not in u-v
print("The actual first quartic is a quadratic square; its positive root and the strict second cubic root are live.")
jac=[coef(S.Poly(S.jacobi(k,1,1,2*x-1),x).monic().as_expr())for k in (7,6,5)]
def scal(q):
    return [ev(c,q)for c in jac]
def dscal(q):
    return [ev(der(c),q)for c in jac]
def row3(a):
    return [a,O-u*(O-a),O-v*(O-a)]
def dp(a):
    return det([scal(x)for x in row3(a)])
def ddp(a):
    xs=row3(a)
    rows=[scal(x)for x in xs]
    return sum((det(rows[:i]+[[k*y for y in dscal(x)]]+rows[i+1:])
                for i,(x,k) in enumerate(zip(xs,[O,u,v],strict=True))),start=Z)
a0,da=isolate(dp,ddp,".76967528",".76967529",102)
_,s0,za=row3(a0)
M=[scal(x)for x in (a0,s0,za)]
theta,beta=solve([row[1:]for row in M[:2]],[-row[0]for row in M[:2]])
for row in M:check(dot(row,[O,theta,beta]))
assert bb("-.331")<theta<bb("-.329") and bb(".047")<beta<bb(".049")
dens=[b+t*c+q*d for b,c,d,t,q in zip(jac[0],jac[1]+[Z],jac[2]+[Z,Z],[theta]*8,[beta]*8,strict=True)]
Dens=lambda q:ev(dens,q)
dDens=lambda q:ev(der(dens),q)
p0,_=isolate(Dens,dDens,".20021275",".20021277")
r0,_=isolate(Dens,dDens,".38729791",".38729793")
o0,_=isolate(Dens,dDens,".59068941",".59068944")
q0,_=isolate(Dens,dDens,".94679958",".94679962")
R=[za,p0,r0,o0,a0,s0,q0]
assert all(b-a>bb(".052")for a,b in zip([Z]+R,R+[O],strict=True))
for x0 in R:check(Dens(x0));nz(dDens(x0))
lam=O-a0
q=(O-q0)/lam
assert 0 not in q and 0 not in q-O and 0 not in q-u and 0 not in q-v
print("Inverse Jacobi attachment gives seven distinct proper sites and both live density controls.")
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
print("Literal middle and final old clean rows set both actual print pairs to zero.")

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
check(U0)
for k in range(12):check(high[k]-ad0[k]+comb0*rh0[k])
print("Exact original two-print high difference now kills the actual ninth contrast.")
Q9=[Z,za,p0,a0,r0,s0,q0,o0,O]
W=[integ(L)for L in card(Q9)]
assert all(w>bb(".015")for w in W)
wn=[W[0],W[1]/2,W[2]*2/5,W[4]*3/7,W[5]/2,W[7],W[2]*3/5,W[4]*4/7]
wo=[Z]*12
wo[0]=W[8]
wo[7]=W[3]
wo[9]=W[5]/2
wo[10]=W[1]/2
wo[11]=W[6]
Xn=[Z,za,p0,r0,s0,o0]
X=Xn+[p0,r0]
assert all(w>bb(".015")for w in wn)
for j in range(14):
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
print("All 14 physical scalar moments, both raw splits and both original seven-moment printed systems at the simultaneous root.")
