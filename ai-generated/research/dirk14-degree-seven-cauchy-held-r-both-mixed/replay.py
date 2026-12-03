from functools import lru_cache
from hashlib import sha256
from itertools import permutations
from math import comb,prod
from pathlib import Path
from runpy import run_path
import sympy as S
from flint import arb,ctx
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
    return [[a/nz(prod((x-z for j,z in enumerate(X)if j!=i),start=O)) for a in y]
            for i,(y,x) in enumerate(zip(P,X,strict=True))]
def masses(X):
    return [integ(hull(X[:i]+X[i+1:]))/nz(prod((x-z for j,z in enumerate(X)if j!=i),start=O))
            for i,x in enumerate(X)]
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
    B=sqrtQ=bb(discr).sqrt()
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
print("First actual quartic and second actual cubic have strict separated live-clock roots.")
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

# Exact rational held-r formulas, derived from the original cardinal sums.
def held_identity():
    T,Zeta=S.symbols("t z")
    I0=lambda p:S.Poly(p,x).integrate().eval(1)-S.Poly(p,x).integrate().eval(0)
    H=(x-1)*(x-T)*(x-Zeta)*(x-Q(4,7))*(x-Q(5,7))
    V=S.factor(I0(x*H)/(I0(H)-H.subs(x,0)/16))
    assert V==(32*T*Zeta-9*T-9*Zeta+4)/(140*T*Zeta-32*T-32*Zeta+9)
    assert S.cancel(I0((x-V)*H)-(x-V).subs(x,0)*H.subs(x,0)/16)==0
    knots=[Q(0),T,Q(4,7),V,Zeta,Q(5,7),Q(1)]
    P=16-120*x+240*x*x-140*x**3
    # Unscaled affine ordinate of beta_i * H_i * nodal'(c_i) / c_i.
    f=lambda i:S.factor(P.subs(x,knots[i])*
                         I0(S.prod(x-c for j,c in enumerate(knots)if j!=i))/knots[i])
    f0,f1=f(1),f(4)
    rr=S.factor(T-f0*(Zeta-T)/(f1-f0))
    N=4640*T*T*Zeta**2-5435*T*T*Zeta+944*T*T-5435*T*Zeta**2+6284*T*Zeta-1088*T+944*Zeta**2-1088*Zeta+188
    D=1180*T*T*Zeta**2-1360*T*T*Zeta+235*T*T-1360*T*Zeta**2+1555*T*Zeta-268*T+235*Zeta**2-268*Zeta+46
    assert S.cancel(rr-N/(7*D))==0
    assert rr.subs({T:ts,Zeta:Q(2,7)})==rs==Q(-688387062,6077730995)
    for j in range(4):assert I0(P*x**j)==int(j==0)
held_identity()

# The scalar r and inverse Jacobi labels are fixed, independently of seed chronology.
def held(z):
    # coefficients of N(t,z)-r D(t,z), in increasing t degree.
    C=bb(188)-1088*z+944*z*z-r*7*(46-268*z+235*z*z)
    B=-1088+6284*z-5435*z*z-r*7*(-268+1555*z-1360*z*z)
    A=944-5435*z+4640*z*z-r*7*(235-1360*z+1180*z*z)
    d=B*B-4*A*C
    assert d>0
    p0,p1=[(-B+i*d.sqrt())/nz(2*A)for i in (-1,1)]
    if p0>p1:p0,p1=p1,p0
    assert p0<p1
    assert bb(".212")<p0<bb(".215")
    D=(1180*z*z-1360*z+235)*p0*p0+(-1360*z*z+1555*z-268)*p0+235*z*z-268*z+46
    nz(D)
    v=(32*p0*z-9*p0-9*z+4)/nz(140*p0*z-32*p0-32*z+9)
    # Fixed actual chronology: one branch throughout, not a permutation path.
    X=[Z,p0,bb(Q(4,7)),v,z,bb(Q(5,7)),O]
    assert all(abs(b-a).lower()>bb(".04")for i,a in enumerate(X)for b in X[i+1:])
    return X
def inv0(z):
    X=held(z)
    w=masses(X)
    assert all(abs(ww).lower()>bb(".01")for ww in w)
    h0=X[1]**3/(6*nz(16-120*X[1]+240*X[1]**2-140*X[1]**3))
    assert nz(h0)
    Y=[O-x for x in X]
    br=[w0/nz(x-r)for x,w0 in zip(X,w,strict=True)]
    check(w[0]-O/16)
    lead=card(X[:4])[0]
    P=[bb(a)for a in (16,-120,240,-140)]
    pi=[p-16*q for p,q in zip(P,lead,strict=True)]
    Iv=dot(br,[integ(pi,x)for x in X])
    K=[x*y/nz(wi*prod((x-a for j,a in enumerate(X)if i!=j),start=O))
       for i,(x,y,wi) in enumerate(zip(X,Y,w,strict=True))]
    K=[a*Y[5]**3/(6*nz(K[5]))for a in K]
    for j in (4,5,6):
        q=[sum((p[k]/nz(X[i]-r) for i,p in enumerate(card(Y[j:]),start=j)),start=Z)
           for k in range(7-j)]
        Ij=integ(q,Y[j])+(K[j]*q[2]if j==4 else Z)
        Iv+=16*w[j]*ev(lead,X[j])*Ij
    return Iv
def heldroot(lo,hi):
    lo,hi=Q(lo),Q(hi)
    # Uniform domain check (the w0 equality is not tested on this broad box).
    X=held(box(lo,hi))
    assert all(abs(w).lower()>bb(".01")for w in masses(X))
    assert all(0 not in x-r for x in X)
    nz(ev(list(map(bb,(16,-120,240,-140))),X[1]))
    nz(X[5]*(O-X[5]))
    a=nz(inv0(bb(lo)))
    b=nz(inv0(bb(hi)))
    assert a*b<0
    s=O if a>0 else -O
    while hi-lo>Q(1,10**83):
        q=(lo+hi)/2
        y=nz(inv0(bb(q)))
        if s*y>0:lo=q
        else:hi=q
    res=box(lo,hi)
    check(inv0(res))
    return res
roots=[
    heldroot(".26379751144",".26379751148"),
    heldroot(".33502735433",".33502735439"),
]
print("Two IVT roots in the same literal held-r chronology; old signed seed weights and clocks are uniformly guarded.")

tree_source=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
assert sha256(tree_source.read_bytes()).hexdigest()=="3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f"
tree=run_path(str(tree_source))

def build(zseed,case):
    xx=held(zseed)
    ww=masses(xx)
    assert all(0 not in a for a in ww)
    check(ww[0]-O/16)
    assert all(ww[i]>0 for i in (0,1,2,3,5)) and ww[4]<0 and ww[6]<0
    for j in range(7):check(dot(ww,[y**j for y in xx])-O/(j+1))
    y=[O-z for z in xx]
    P=[bb(q)for q in (16,-120,240,-140)]
    hh=[Z]+[ev(P,z)for z in xx[1:]]
    mu=xx[1]**3/(6*nz(hh[1]))
    hh=[mu*q for q in hh]
    bary=[O/nz(w*prod((x-a for j,a in enumerate(xx)if i!=j),start=O))
          for i,(w,x) in enumerate(zip(ww,xx,strict=True))]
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
    dd=[dot(L,[x**3 for x in xx])/ww[i]-x**4/4 for i,(L,x) in enumerate(zip(B,xx,strict=True))]
    br0=[w/nz(x-r)for x,w in zip(xx,ww,strict=True)]
    Ah=[dot(L,hh)/ww[i]for i,L in enumerate(B)]
    dh=sum((h/prod((x-a for j,a in enumerate(xx[:4])if j!=i),start=O)
            for i,(x,h) in enumerate(zip(xx[:4],hh[:4],strict=True))),start=Z)
    check(dot(br0,Ah)-dh*dot(br0,dd)-mu*inv0(zseed))
    dlast=O/nz(prod(x-r for x in xx[3:]))
    trho=-dot(br0,dd)/dlast
    xu=[O/nz(prod(y[i]-y[j]for j in range(3,7)if j!=i))for i in range(3,7)]
    xv=[O/nz(prod(xx[i]-xx[j]for j in range(4)if j!=i))for i in range(4)]
    for i in range(4):
        for j in range(4):
            B[i+3][j]+=trho*xu[i]*xv[j]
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
    A10,S1=rebuild(u,[],sol1)
    assert nz(S1)
    assert 0 not in dot(ww,[x**4*h for x,h in zip(xx,hh,strict=True)])
    M2=tr([FF,U,V])
    assert abs(det(M2[:3])).lower()>bb(".001")
    sol2=solve(M2[:3],Jv[:3])
    for w0,w1 in zip(M2,Jv,strict=True):check(dot(w0,sol2)-w1)
    A11,S2=rebuild(v,[u],sol2)
    check(S2)
    M3=tr([FF,U,V,E(q)])
    assert abs(det(M3)).lower()>bb(".29")
    sol3=solve(M3,J(q))
    A12,S3=rebuild(q,[u,v],sol3)
    check(S3)
    CA=C9+[u,v,q]
    A=[row[:i+1]for i,row in enumerate(A9)]+[A10,A11,A12]
    assert all(len(row)==i+1 for i,row in enumerate(A))
    for row,c in zip(A,CA,strict=True):check(sum(row,start=Z)-c)
    print("Both original clean-row print pairs zero; first print live in the literal old chronology.")

    @lru_cache(None)
    def phi(t):
        if not t:return [O]*12
        return [prod(row,start=O)for row in zip(*([dot(L,phi(u))for L in A]for u in t))]
    F6,F7,F8=[],[],[]
    cnt=0
    for n in range(1,9):
        for T in tree["trees"](n):
            VPhi=phi(T)
            cp=[x**(n-1)*bb(Q(n,tree["den"](T)))for x in CA]
            f=[a-b for a,b in zip(VPhi,cp,strict=True)]
            for i in ((0,7,9,10,11)if n<=7 else (0,7)):
                check(f[i])
            F8.append(f)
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

    Ac=[[lam*a for a in L]for L in A]
    Cphys=[lam*x for x in CA]
    F7c=tr([[x**j for x in Cphys]for j in range(8)]+F6)
    assert form(F7c)[0]==12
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
    assert all(w>bb(".017")for w in wn) and all(w>0 for w in wo if w!=Z)
    for j in range(14):
        check(dot(wo,[(O-x)**j for x in Cphys])+dot(wn,[x**j for x in X])-O/(j+1))
    def reflect(f):
        return [sum((u*comb(k,j)*(-1)**j for k,u in enumerate(f)if k>=j),start=Z)
                for j in range(len(f))]
    dvec=[[x**j*d for x,d in zip(Cphys,d0,strict=True)]for j in range(3)]
    oldmask=(0,7,9,10,11)
    dec_d=[reflect(decode(f)[:8])for f in dvec]
    oldY=[O-Cphys[i]for i in oldmask]
    for poly in dec_d:
        for y0 in oldY:check(ev(poly,y0))
    offt=(p0,r0,o0)
    for y0 in offt:assert all(0 not in y0-y for y in oldY)
    MR=[[ev(poly,y0)for y0 in offt]for poly in dec_d]
    assert 0 not in det(MR)
    assert 0 not in det([L[:2]for L in MR[:2]])
    assert all(any(0 not in MR[i][j] for i in (0,1))for j in range(3))
    for j in (0,1):check(dot(nu,dvec[j]))
    highpoly=reflect(decode(high)[:8])
    Mh=[ev(highpoly,y0)for y0 in offt]
    c0,c1=solve(tr([L[:2]for L in MR[:2]]),Mh[:2])
    for p0v,p1v,p2v in zip(MR[0],MR[1],Mh,strict=True):check(p2v-c0*p0v-c1*p1v)
    gammas=[]
    for printvec in (rh0,ad0):
        T=reflect(decode(printvec)[:8])
        gamma=[-ev(T,x)*(2 if i in (1,4)else 1)for i,x in enumerate(X)]
        check(gamma[1])
        assert nz(gamma[4])
        for j in range(7):
            check(dot([w*(O-x)**j for w,x in zip(wo,Cphys)],printvec)+
                  dot(wn,[(ev(T,x)+g)*x**j for g,x in zip(gamma,X)]))
            check(dot(wn,[w*x**j for w,x in zip(gamma,X)])+integ([Z]*j+T))
        gammas.append(gamma)



    D3p=[dot(L,[x**3 for x in Cphys])-x**4/4 for L,x in zip(Ac,Cphys,strict=True)]
    Ahp=[dot(L,[lam**3*h for h in h0])for L in Ac]
    for vv0 in (D3p,Ahp):
        mix=[lam**3*h*q for h,q in zip(h0,vv0,strict=True)]
        check(dot(nu,mix))
        for i in (0,7,9,10,11):check(mix[i])
        mkp=reflect(decode(mix)[:8])
        vls=[ev(mkp,y0)for y0 in offt]
        c0m,c1m=solve(tr([L[:2]for L in MR[:2]]),vls[:2])
        for vm0,vm1,vm in zip(MR[0],MR[1],vls,strict=True):check(vm-c0m*vm0-c1m*vm1)
    F8span=F6+[d0,[x*d for x,d in zip(Cphys,d0,strict=True)],rh0]
    MM=tr(F8span)
    rank,ids,_,piv=form(MM,k=7)
    assert rank==7 and piv==list(range(7))
    sq=[MM[i]for i in ids[:7]]
    for f in F8:
        cf=solve(sq,[f[i]for i in ids[:7]])
        for row,value in zip(MM,f,strict=True):check(dot(row,cf)-value)
    print(f"Root {case}: 200 literal old profiles, 14 scalar moments, 14 print moments, both mixed zeros.")
    print(f"Root {case}: actual F6/F7/F8 ranks 4/5/7; signed P7+F6 decoder rank 12; off ranks 2/3.")
    return dict(locals())
BRANCHES=[build(z,i)for i,z in enumerate(roots,1)]
