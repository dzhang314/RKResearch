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
jac6=coef(S.Poly(S.jacobi(6,1,1,2*x-1),x).monic().as_expr())
def isolate(f,d,a,b,digits=170):
    lo,hi=Q(a),Q(b)
    p=nz(f(bb(lo)))
    assert p*nz(f(bb(hi)))<0
    sg=O if p>0 else -O
    if d is not None:nz(d(box(lo,hi)))
    while hi-lo>Q(1,10**digits):
        m=(lo+hi)/2
        if sg*nz(f(bb(m)))>0:lo=m
        else:hi=m
    return box(lo,hi)
D=lambda a:ev(jac6,a)
dD=lambda a:ev(der(jac6),a)
RR=[isolate(D,dD,L,H)for L,H in
    ((".06412992",".06412994"),(".20414990",".20414992"),(".39535038",".39535041"),
     (".60464960",".60464962"),(".79585008",".79585010"),(".93587006",".93587008"))]
a0,p0,s0,q0,r0,za=RR
X8=[Z]+RR+[O]
assert all(b-a>bb(".06")for a,b in zip(X8,X8[1:]))
lam=O-a0
u,v,q=[(O-t)/lam for t in (s0,za,q0)]
U,V,Jv=E(u),E(v),J(v)

def exact_first_rank():
    y,a,t=S.symbols("y alpha u")
    Js=lambda f:S.Poly(f,x).integrate().as_expr()
    Hs=lambda f:S.Poly(f-f.subs(x,y),x).exquo(S.Poly(x-y,x)).integrate().eval(1)
    fs=lambda f:S.expand(a*f.subs(x,y)-Hs(f))
    es=[fs(p)for p in pol]
    js=[fs(Js(p))for p in pol]
    QQ=S.expand(js[0]*es[1]-js[1]*es[0])
    rem=lambda f:S.rem(S.expand(f),QQ,a)
    e=[p.subs(x,t)for p in pol]
    j=[Js(p).subs(x,t)for p in pol]
    def small(ii):
        MM=[[es[k],e[k],j[k]]for k in (0,1,ii)]
        d=sum((-1)**sum(q[i]>q[j]for i in range(3)for j in range(i+1,3))*
              prod(MM[i][q[i]]for i in range(3))for q in permutations(range(3)))
        return S.Poly(d,t).exquo(S.Poly(t**4*(t-1)**4,t)).as_expr()
    W=[rem(es[0]*g-js[0]*f)for f,g in zip(es[2:],js[2:],strict=True)]
    R=S.Poly(W[1]*small(2)-W[0]*small(3),t)
    cc=[S.factor(rem(f))for f in R.all_coeffs()]
    m=S.lcm([S.denom(z)for z in cc])
    assert S.expand(m-151200*y*y*(y-1)**2*(7*y*y-7*y+2)**2)==0
    Rstar=sum(S.cancel(m*f)*t**k for k,f in enumerate(reversed(cc)))
    Al,Be=S.Poly(Rstar,a).all_coeffs()
    zz=S.Poly(QQ,a).all_coeffs()
    D0=56*y*t**3-84*y*t*t+40*y*t-6*y-49*t**4+70*t**3-31*t*t+4*t
    assert S.expand(zz[0]*Be**2-zz[1]*Be*Al+zz[2]*Al**2
                    -y**4*(y-1)**4*(7*y*y-7*y+2)**2*D0**2)==0
    return S.Poly(Al,y,t),S.Poly(Be,y,t)

Rlead,Rcnst=exact_first_rank()
den=56*u**3-84*u*u+40*u-6
r=(49*u**4-70*u**3+31*u*u-4*u)/nz(den)
assert bb("-.130540")<r<bb("-.130539")
evaluate=lambda P:sum((bb(a)*r**i*u**j for (i,j),a in P.terms()),start=Z)
alpha=-evaluate(Rcnst)/nz(evaluate(Rlead))
assert bb("-2.164")<alpha<bb("-2.163")
FF=[alpha*z-H(P,r)for z,P in zip(E(r),C,strict=True)]
GG=[alpha*z-H(P,r)for z,P in zip(J(r),I,strict=True)]
check(GG[0]*FF[1]-GG[1]*FF[0])
WR=[FF[0]*j-GG[0]*f for f,j in zip(FF,GG,strict=True)]
check(det(tr([FF,U,WR,J(u)])))
print("Eight Lobatto sites; exact genuine first-rank pole function and original pilot, no second-zero chart.")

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
    heldroot(".26419767313",".26419767316"),
    heldroot(".33880714941",".33880714944"),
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
    assert bb("41.6")<vv<bb("41.7")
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
    R1=[sol1[0]*a+sol1[1]*b-j for a,b,j in zip(FF,U,J(u),strict=True)]
    M2=tr([FF,U,V,[-a for a in R1]])
    assert abs(det(M2)).lower()>bb("1e-6")
    sol2=solve(M2,Jv)
    kz=sol2[3]
    assert bb(".0277")<kz<bb(".0279")
    A11,S2=rebuild(v,[u],sol2[:3])
    check(S2-kz*S1)
    M3=tr([FF,U,V,E(q)])
    assert abs(det(M3)).lower()>bb("1e-6")
    kq=O/2
    sol3=solve(M3,[j+kq*s for j,s in zip(J(q),R1,strict=True)])
    A12,S3=rebuild(q,[u,v],sol3)
    check(S3-kq*S1)
    CA=C9+[u,v,q]
    A=[row[:i+1]for i,row in enumerate(A9)]+[A10,A11,A12]
    assert all(len(row)==i+1 for i,row in enumerate(A))
    for row,c in zip(A,CA,strict=True):check(sum(row,start=Z)-c)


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
        for i in (0,7):check(vp0[i])
        assert all(0 not in vp0[i]for i in (9,10,11))
        check(vp0[10]-kz*vp0[9])
        check(vp0[11]-kq*vp0[9])
    comb0=ad0[9]/rh0[9]
    high=[a-comb0*b for a,b in zip(ad0,rh0,strict=True)]
    U0=dot(nu,high)
    check(U0)
    for k in range(12):check(high[k]-ad0[k]+comb0*rh0[k])

    def reflect(f):
        return [sum((u*comb(k,j)*(-1)**j for k,u in enumerate(f)if k>=j),start=Z)
                for j in range(len(f))]
    def offpol(f):return reflect(decode(f)[:8])
    oldmask=(0,7,9,10,11)
    dvec=[[x**j*d for x,d in zip(Cphys,d0,strict=True)]for j in range(3)]
    dec_d=[offpol(f)for f in dvec]
    off=(Z,p0,r0)
    for pp in dec_d:
        for i in oldmask:check(ev(pp,O-Cphys[i]))
    MR=[[ev(poly,y0)for y0 in off]for poly in dec_d]
    assert 0 not in det(MR)
    assert 0 not in det([r[1:]for r in MR[:2]])
    for d in dvec[:2]:check(dot(nu,d))
    hp1=offpol(high)
    dif=[ev(hp1,y0)for y0 in off]
    c0,c1=solve(tr([L[1:]for L in MR[:2]]),dif[1:])
    for t0,t1,t2 in zip(MR[0],MR[1],dif,strict=True):check(t2-c0*t0-c1*t1)
    D3p=[dot(L,[x**3 for x in Cphys])-x**4/4 for L,x in zip(Ac,Cphys,strict=True)]
    Ahp=[dot(L,[lam**3*h for h in h0])for L in Ac]
    for V0 in (D3p,Ahp):
        mix=[lam**3*h*q for h,q in zip(h0,V0,strict=True)]
        check(dot(nu,mix))
        for i in oldmask:check(mix[i])
    F8span=F6+[dvec[0],dvec[1],rh0]
    MM=tr(F8span)
    rank,ids,_,piv=form(MM,k=7)
    assert rank==7 and piv==list(range(7))
    sq=[MM[i]for i in ids[:7]]
    for f in F8:
        cf=solve(sq,[f[i]for i in ids[:7]])
        for row,value in zip(MM,f,strict=True):check(dot(row,cf)-value)
    print(f"Seed {case}: 200 original old rooted profiles; actual F6/F7/F8 ranks 4/5/7, mixed zeros and no extra off rank.")

    W=masses(X8)
    assert all(w>bb(".017")for w in W)
    wo=[Z]*12
    wo[0],wo[7]=W[7],W[1]
    wo[9],wo[10],wo[11]=W[3]/2,W[6]/2,W[4]/2
    # The full physical indexing is one chosen continuation; strictly only its first four rows are built.
    X=[Z,p0,q0,p0,s0,za,r0,p0]
    wn=[W[0],2*W[2]/9,W[4]/2,W[2]/3,W[3]/2,W[6]/2,W[5],4*W[2]/9]
    assert all(w>bb(".017")for w in wn)
    for j in range(14):
        check(dot(wo,[(O-x)**j for x in Cphys])+dot(wn,[x**j for x in X])-O/(j+1))

    # Four literal reverse rows, in a separate normalized direction.
    p,y=p0,q0
    h1=p**3/6
    h2=-h1
    A0=[Z]
    A1=[p/2,p/2]
    A2=solve(matrix([Z,p,y]),[y,y*y/2,y**3/3])
    g1=A1[1]*h1
    gq=A2[1]*h1
    assert nz(gq)
    d31=p**4/4
    d3q=dot(A2,[Z,p**3,y**3])-y**4/4
    delta=d3q/nz(gq)
    beta=(d31-delta*g1)/nz(h1)
    num=solve(matrix([Z,p,y]),[p,p*p/2,p**3/3+h2])
    d32=dot(num,[Z,p**3,y**3])-p**4/4
    g2=(d32-beta*h2)/nz(delta)
    assert 0 not in g2-g1*h2/h1
    self0=(g2-num[1]*h1)/nz(h2-h1)
    A3=[num[0],num[1]-self0,num[2],self0]
    assert nz(A3[2]) and nz(A3[3])
    AR=[A0,A1,A2,A3]
    assert all(len(row)==i+1 for i,row in enumerate(AR))

    # Choose original physical split of the live sixth residual on the triple.
    PP=offpol(rh0)
    GG0=[-ev(PP,x)*(2 if i in (2,4,5)else 1)for i,x in enumerate(X)]
    for i in (2,4,5):assert nz(GG0[i])
    hr=[Z,h1,Z,h2,Z,Z,Z,-(wn[1]*h1+wn[3]*h2)/wn[7]]
    Hv=[w*h for w,h in zip(wn,hr,strict=True)]
    gv=[Z,g1,gq,g2,Z,Z,Z,-(wn[1]*g1+wn[3]*g2)/wn[7]]
    Vsites=(p,y,s0,za)
    def Qder(i):
        return nz(prod(Vsites[i]-Vsites[j]for j in range(4)if j!=i))
    fac=GG0[2]*wn[2]*gq*Qder(1)
    for i,j in ((4,2),(5,3)):gv[i]=fac/nz(Qder(j)*wn[i]*GG0[i])
    Gv=[w*g for w,g in zip(wn,gv,strict=True)]
    ixp=(1,3,7)
    rect=[[Zs[i]for i in ixp]for Zs in (wn,Hv,Gv)]
    assert 0 not in det(rect)
    gz=solve(rect,[-W[2]*ev(PP,p),Z,fac/Qder(0)])
    for i,g in zip(ixp,gz,strict=True):GG0[i]=g
    ranges=([("-.000828","-.000827"),("-.001118","-.001117"),("-.001697","-.001696")]
            if case==1 else [("-.000809","-.000808"),("-.001098","-.001097"),("-.001674","-.001673")])
    assert all(bb(a)<g<bb(b)for g,(a,b) in zip(gz,ranges,strict=True))
    assert all(0 not in gz[i]-gz[j]for i in range(3)for j in range(i+1,3))
    QG=[x*g for x,g in zip(X,Gv,strict=True)]
    Q2G=[x*x*g for x,g in zip(X,Gv,strict=True)]
    for k in range(4):check(dot(GG0,[h*x**k for h,x in zip(Hv,X,strict=True)]))
    for Vq in (Gv,QG,Q2G):check(dot(GG0,Vq))
    assert form([Hv,Gv,QG,Q2G])[0]==4
    act=lambda v:[dot(L,v[:i+1])for i,L in enumerate(AR)]
    def DR(j):
        return [wn[i]*(a-X[i]**(j+1)/(j+1))for i,a in enumerate(act([x**j for x in X]))]
    for j in (0,1):
        for v0 in DR(j):check(v0)
    for a,b in zip(DR(2),Hv[:4],strict=True):check(a-b)
    for a,b,c in zip(DR(3),Hv[:4],Gv[:4],strict=True):check(a-beta*b-delta*c)
    for m,a in enumerate(act(hr)):check(wn[m]*a-Gv[m])
    for m,a in enumerate(act([h*x for h,x in zip(hr,X,strict=True)])):check(wn[m]*a-p*Gv[m])
    W9=tr([Hv,Gv,QG])
    for v0 in (DR(4),[wn[i]*q for i,q in enumerate(act(gv))]):
        n0=solve(W9[1:4],v0[1:4])
        for L,t in zip(W9[:4],v0,strict=True):check(dot(L,n0)-t)
    W8=tr([Hv,Gv,QG,Q2G])
    assert form(W8)[0]==4
    # Verify the actual D5 and XG unary restrictions in the same physical W8 target.
    MGX=[w*v for w,v in zip(wn[:4],act([x*g for x,g in zip(X,gv,strict=True)]),strict=True)]
    for v0 in (DR(5),MGX):
        n0=solve([r[:3]for r in W8[1:4]],v0[1:4])
        c0=n0+[Z]
        for L,t in zip(W8[:4],v0,strict=True):check(dot(L,c0)-t)
    gammas=[GG0, [comb0*g-ev(hp1,x)for g,x in zip(GG0,X,strict=True)]]
    for printvec,gg in zip((rh0,ad0),gammas,strict=True):
        T=offpol(printvec)
        for j in range(7):
            check(dot([w*(O-x)**j for w,x in zip(wo,Cphys)],printvec)+
                  dot(wn,[(ev(T,x)+g)*x**j for g,x in zip(gg,X,strict=True)]))
            check(dot(wn,[g*x**j for g,x in zip(gg,X,strict=True)])+integ([Z]*j+T))
    print(f"Seed {case}: all 14 scalar, all 14 genuine print tests across the physical copies; three shared prints live.")
    print(f"Seed {case}: literal origin, p1, shared q, p2; unequal raw triple heights and all local scalar/marked restrictions through D5.")
    return dict(locals())
BRANCHES=[build(z,i)for i,z in enumerate(roots,1)]
