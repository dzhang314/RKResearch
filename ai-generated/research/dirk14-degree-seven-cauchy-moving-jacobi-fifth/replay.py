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
def detector_identities():
    R,Y,a=S.symbols("R Y a")
    Jp=[S.integrate(p,(x,0,x))for p in pol]
    e=lambda P,s:S.Matrix([S.Poly(p,x).eval(s)for p in P])
    h=lambda P:S.Matrix([sum(q.nth(j)*sum(R**k/S.Integer(j-k)for k in range(j))
                              for j in range(1,q.degree()+1))
                           for p in P for q in [S.Poly(p,x)]])
    Er=e(pol,R)
    F=a*Er-h(pol)
    G=a*e(Jp,R)-h(Jp)
    D=lambda *cols:S.factor(S.Matrix.hstack(*cols).det())
    q=S.Poly(D(G[:2,0],F[:2,0]),a)
    assert S.factor(q.nth(2)-R**4*(R-1)**4*(7*R**2-7*R+2)/3)==0
    assert S.factor(S.discriminant(q.as_expr(),a)-R**2*(R-1)**2*(16*R**2-16*R+1)/32400)==0
    assert S.factor(D(F[:2,0],Er[:2,0])+R*(R-1)/30)==0
    third=D(F,Er,e(pol,Y),e(Jp,Y))
    assert S.factor(third+R*Y**4*(R-1)*(R-Y)*(Y-1)**4*
                    (R*(7*Y**2-7*Y+2)-Y*(5*Y**2-4*Y+1))/3)==0

detector_identities()
P6=S.Poly(S.jacobi(6,1,1,2*x-1),x).monic()
J6=coef(P6.as_expr())
def isolate0(lo,hi,F):
    lo,hi=Q(lo),Q(hi)
    sg=O if nz(F(bb(lo)))>0 else -O
    assert sg*nz(F(bb(hi)))<0
    while hi-lo>Q(1,10**113):
        p=(lo+hi)/2
        if sg*nz(F(bb(p)))>0:lo=p
        else:hi=p
    return box(lo,hi)
ea,e2,e5=[isolate0(l,h,lambda q:ev(J6,q))for l,h in [
    (".0641299257",".0641299258"),(".3953503910",".3953503911"),
    (".9358700742",".9358700743"),
]]
lam=O-e2
u=(O-e5)/lam
v=(O-ea)/lam
r=u*(5*u*u-4*u+1)/nz(7*u*u-7*u+2)
assert bb(".05016090")<r<bb(".05016092")
assert bb(".10606130")<u<bb(".10606131")
assert bb(".0")<lam<bb("1")
Ea,Ja=E(r),J(r)
H0=[H(f,r)for f in C]
JH=[H(f,r)for f in I]
pa=nz(det([Ja[:2],Ea[:2]]))
pb=-det([Ja[:2],H0[:2]])-det([JH[:2],Ea[:2]])
pc=det([JH[:2],H0[:2]])
disc=pb*pb-4*pa*pc
assert disc>0
roots0=[(-pb+i*disc.sqrt())/(2*pa)for i in (-1,1)]
aa=[z for z in roots0 if bb("-4.334")<z<bb("-4.332")]
assert len(aa)==1
alpha=aa[0]
FF=[alpha*x-y for x,y in zip(Ea,H0,strict=True)]
GG=[alpha*x-y for x,y in zip(Ja,JH,strict=True)]
check(GG[0]*FF[1]-GG[1]*FF[0])
check(det([FF[:2],Ea[:2]])+r*(r-O)/30)
U,Ju=E(u),J(u)
V,Jv=E(v),J(v)
check(det(tr([FF,Ea,U,Ju])))
assert all(abs(x-y).lower()>bb(".02")for i,x in enumerate([Z,O,r,u,v])for y in [Z,O,r,u,v][i+1:])
print("Exact three-site Jacobi ingress and two causal old detector squares.")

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
    heldroot(".25633592199",".25633592203"),
    heldroot(".28791204127",".28791204131"),
]
print("Two IVT roots in the same literal held-r chronology; old signed seed weights and clocks are uniformly guarded.")

here=Path(__file__).resolve().parents[1]
for name,checksum in (
    ("dirk14-degree-seven-cauchy-held-r-both-mixed",
     "9112efcd7a5a8e401ca84a9f56b3544f5e113e5aa597df85012ca717c31e127f"),
    ("dirk14-degree-seven-cauchy-two-gate-shape-rank",
     "aa42cd9f3a26401c2ad69871e179aea927a7d46683d12dbd32603114086a0cb6"),
):
    assert sha256((here/name/"README.md").read_bytes()).hexdigest()==checksum
tree_source=here/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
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
    assert bb("-.40")<vv<bb("-.38")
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
    f1=[FF[:2],Ea[:2]]
    sol1=solve(tr(f1),Ja[:2])
    A10,S1=rebuild(r,[],sol1)
    assert bb("-.0048")<A10[8]<bb("-.0043")
    assert nz(S1)
    M2=tr([FF,Ea,U])
    assert abs(det(M2[:3])).lower()>bb("1e-11")
    sol2=solve(M2[:3],Ju[:3])
    for LL,T in zip(M2,Ju,strict=True):check(dot(LL,sol2)-T)
    A11,S2=rebuild(u,[r],sol2)
    check(S2)
    M3=tr([FF,Ea,U,V])
    assert abs(det(M3)).lower()>bb("1e-10")
    sol3=solve(M3,Jv)
    A12,S3=rebuild(v,[r,u],sol3)
    check(S3)
    CA=C9+[r,u,v]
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
        for i in (0,7,10,11):check(vp0[i])
        assert 0 not in vp0[9]
    comb0=ad0[9]/rh0[9]
    high=[a-comb0*b for a,b in zip(ad0,rh0,strict=True)]
    U0=dot(nu,high)
    assert 0 not in U0
    assert bb("-.000002")<U0<bb("-.0000001")
    for k in range(12):check(high[k]-ad0[k]+comb0*rh0[k])

    D3p=[dot(L,[x**3 for x in Cphys])-x**4/4 for L,x in zip(Ac,Cphys,strict=True)]
    Ahp=[dot(L,[lam**3*h for h in h0])for L in Ac]
    for v0 in (D3p,Ahp):
        mix=[lam**3*h*q for h,q in zip(h0,v0,strict=True)]
        check(dot(nu,mix))
        for i in (0,7,9,10,11):check(mix[i])
    d1=[x*d for x,d in zip(Cphys,d0,strict=True)]
    F8span=F6+[d0,d1,rh0,ad0]
    MM=tr(F8span)
    rank,ids,_,piv=form(MM,k=8)
    assert rank==8 and piv==list(range(8))
    sq=[MM[i]for i in ids[:8]]
    for f in F8:
        cf=solve(sq,[f[i]for i in ids[:8]])
        for row,value in zip(MM,f,strict=True):check(dot(row,cf)-value)
    # Demonstrate a true nonflat rooted input on the first copy, while the second is pure.
    T=(((),(),(),()),)
    f9=phi(T)[8]-r**5/5
    assert bb("-.00030")<f9<bb("-.00026")
    check(phi(T)[9]-r**5/5)
    assert any(0 not in f[8]for f in F7)
    for f in F7:check(f[9])
    print(f"Seed {case}: 200 literal old rooted profiles, live causal ninth tap into the truly pure tenth, distinct true first copy.")
    print(f"Seed {case}: full degree-seven decoder, ranks 4/5/8, both mixed zeros; both actual last print pairs zero.")
    return dict(locals())
BRANCHES=[build(z,i)for i,z in enumerate(roots,1)]

def fourth_factor():
    t,y,a,b=S.symbols("t y a b")
    Jt=lambda P,q:S.Poly(P,t).integrate().eval(q)
    h=y**3/6
    tap_a=Jt(t*(t-a),a)/(y*(y-a))
    D3_a=-Jt(t*(t-y)*(t-a),a)
    delta=S.cancel(D3_a/(tap_a*h))
    assert S.cancel(delta-3*(a-2*y)*(a-y)/y**2)==0
    assert S.cancel(y*(y-a)*(y-b)/h-delta-3*(2*b-a)*(a-y)/y**2)==0
    assert S.cancel(Jt(t*(t-a)*(t-b),b)-b**3*(2*a-b)/12)==0
fourth_factor()

# Actual moved scalar attachment. All numbers are in the reflected X coordinate.
s=O-lam*r
B00=hull([O,s,ea,e2,e5])
Pzero=hull([ea,e2,e5])
a1,a3,a4=[isolate0(l,h,lambda z:ev(J6,z))for l,h in [
    (".2041499092",".2041499094"),(".6046496088",".6046496091"),
    (".7958500906",".7958500908"),
]]
E=[a1,a3,a4]
Jroots=[ea,a1,e2,a3,a4,e5]
for i,r0 in enumerate(Jroots):
    assert 0<r0<1
    assert all(r0<d0 for d0 in Jroots[i+1:])
for j in range(6):
    assert S.integrate(x*(1-x)*P6.as_expr()*x**j,(x,0,1))==0
C3=hull(E)
db=lambda Q0,v0:ev([j*a for j,a in enumerate(Q0)if j],v0)
gJ=[integ([Z]+P+[Z])-integ([Z,Z]+P)for P in card(Jroots)]
for j in range(12):
    check(dot(gJ,[z**j for z in Jroots])-bb(Q(1,j+2))+bb(Q(1,j+3)))
assert all(g>0 for g in gJ)
def isolate_span(lo,hi,F,digits):
    lo,hi=Q(lo),Q(hi)
    sg=O if nz(F(bb(lo)))>0 else -O
    assert sg*nz(F(bb(hi)))<0
    while hi-lo>Q(1,10**digits):
        p=(lo+hi)/2
        if sg*nz(F(bb(p)))>0:lo=p
        else:hi=p
    return box(lo,hi)

# The actual third proper off receiver from the two genuine fifth flags.
t,A,Bc,Cc,hp,hq,hr,sig,kp,V=S.symbols("t a b c P Q R sigma k V")
Cs=t**3-A*t**2+Bc*t-Cc
Rs=t**3-hp*t**2+hq*t-hr
jS=lambda f:S.cancel(S.Poly(t*f,t).integrate().as_expr()/t)
remS=lambda f:[S.rem(S.expand(f),Rs,t).coeff(t,i)for i in range(3)]
DD=60*S.Matrix([remS(Cs),remS(t*Cs),remS(jS(Rs))]).det()
GG=60*S.Matrix([remS(Cs),remS(t*Cs),remS(jS(Cs))]).det()
F=(2*kp**2+Bc*kp)*sig-3*A*kp**2-Cc*(sig**2-3*kp)
d4=S.Poly(S.expand(DD.subs({hp:sig+V,hq:kp+sig*V,hr:kp*V})+5*F*V**3),V)
mg=S.Poly(S.expand(GG.subs({hp:sig+V,hq:kp+sig*V,hr:kp*V})),V)
assert d4.degree()==mg.degree()==2
rr=S.resultant(d4.as_expr(),mg.as_expr(),V)
r1=S.Poly(S.rem(rr,F,sig),sig)
assert r1.degree()==1
K0=A*Cc*kp-Bc*kp**2-Cc**2+kp**3
K1=4*A**2*kp**2+4*A*Cc*kp-2*Bc**2*kp-8*Bc*kp**2+Cc**2-8*kp**3
K2=12*A**2*Cc*kp-A*Bc**2*kp-4*A*Bc*kp**2+12*A*kp**3-Bc**2*Cc-12*Bc*Cc*kp-36*Cc*kp**2
assert S.expand(S.resultant(rr,F,sig)-810000*Cc**8*K0**6*K1**2*K2**2)==0
def emit_expr(f,L,vs):
    f,g=S.fraction(S.cancel(f))
    def evaluate(h):
        return sum((bb(a)*prod((L[v]**k for v,k in zip(vs,j,strict=True)),start=O)
                    for j,a in S.Poly(h,*vs).terms()),start=Z)
    return evaluate(f)/nz(evaluate(g))
M0={A:-C3[2],Bc:C3[1],Cc:-C3[0]}
def Kv(f,x):
    return emit_expr(f,{**M0,kp:x},[A,Bc,Cc,kp])
nz(Kv(S.diff(K2,kp),box(Q(".2241634189"),Q(".2241634191"))))
kk0=isolate_span(".2241634189",".2241634191",lambda x:Kv(K2,x),99)
check(Kv(K2,kk0))
nz(Kv(K0,kk0)*Kv(K1,kk0))
R0,R1=[Kv(r1.nth(j),kk0)for j in range(2)]
ss=-R0/nz(R1)
disc0=ss*ss-4*kk0
assert disc0>0
xj,zj=[(ss+z*disc0.sqrt())/2 for z in (-1,1)]
Ed=lambda f:emit_expr(f,{**M0,kp:kk0,sig:ss},[A,Bc,Cc,kp,sig])
check(Ed(F))
a0,a1c,a2=[Ed(d4.nth(i))for i in range(3)]
b0,b1,b2=[Ed(mg.nth(i))for i in range(3)]
nz(a2*b2)
tj=(a0*b2-a2*b0)/nz(a2*b1-a1c*b2)
check(a0+a1c*tj+a2*tj*tj)
check(b0+b1*tj+b2*tj*tj)
assert bb(".31889262")<xj<bb(".31889264")
assert bb(".70294323")<zj<bb(".70294326")
assert bb(".76141583")<tj<bb(".76141585")
nz(xj*zj*(2*zj-xj)*(2*xj-zj)*(xj-zj)*tj)
check(xj*xj*(2*zj-xj)*ev(C3,zj)-zj*zj*(2*xj-zj)*ev(C3,xj))
K=bb(Q(1,10**10))
LL=[-gJ[i]*(z-s)*ev(Pzero,z)for i,z in zip((1,3,4),E,strict=True)]
Rvalues=[K/nz(L*(z-xj)*(z-zj)*(z-tj)*db(C3,z))for z,L in zip(E,LL,strict=True)]
R2=solve(tr(matrix(E)),Rvalues)
Q3=[a+b for a,b in zip(C3,R2+[Z],strict=True)]
for v,w0 in zip(E,Rvalues,strict=True):check(ev(Q3,v)-w0)
filler=[isolate_span(l,h,lambda z:ev(Q3,z),81)for l,h in [
    (".19",".22"),(".59",".62"),(".815",".830"),
]]
proper=[xj,zj,tj]+filler
X=[Z,s]+proper
Uwhole=[Z,O,ea,e2,e5,s]+proper
assert len(Uwhole)==12 and all(abs(a-b).lower()>bb(".03")for i,a in enumerate(Uwhole)for b in Uwhole[i+1:])
WS=masses(Uwhole)
assert all(abs(a).lower()>bb(".0013")for a in WS)
Q6=hull(proper)
TapMass=[WS[6+i]*proper[i]*ev(B00,proper[i])*db(Q6,proper[i])
         for i in range(6)]
for j,Vv in enumerate(proper):
    check(TapMass[j]+K/nz(ev(C3,Vv)))
check(xj*xj*(2*zj-xj)*TapMass[0]-zj*zj*(2*xj-zj)*TapMass[1])
# Both original hull moments equally follow from exact Gaussian atom weights.
for j in range(2):
    check(sum((L*ev(Q3,z)*(z-xj)*(z-zj)*(z-tj)*z**j for L,z in zip(LL,E,strict=True)),start=Z))
for j in range(14):check(dot(WS,[z**j for z in Uwhole])-bb(Q(1,j+1)))
wn=[WS[0],WS[5]/2]+WS[6:]
wo=[Z]*12
wo[0],wo[7],wo[9],wo[10],wo[11]=WS[1],WS[3],WS[5]/2,WS[4],WS[2]
assert all(abs(a).lower()>bb("1e-6")for a in wn)
def14=dot(WS,[z**14 for z in Uwhole])-bb(Q(1,15))
nz(def14)
print("Twelve scalar labels; all five measured old and eight new weights live; exact fourth/fifth moment gates and all 14 original scalar moments.")
print("The degree-fourteen scalar moment is strictly nonzero.")

def reflect(f):
    return [sum((u*comb(k,j)*(-1)**j for k,u in enumerate(f)if k>=j),start=Z)
            for j in range(len(f))]
def old_new(BB):
    Cphys=BB["Cphys"]
    decode=BB["decode"]
    offpol=lambda vv:reflect(decode(vv)[:8])
    d=BB["d0"]
    rho,Delta=BB["rh0"],BB["high"]
    T,U=offpol(rho),offpol(Delta)
    assert 0 not in U[7]
    S7=[Z]+J6
    S7=[a-b for a,b in zip(S7,J6+[Z],strict=True)]
    k=ev(T,s)/nz(ev(S7,s))
    e=(k*S7[7]-T[7])/nz(U[7])
    assert 0 not in k
    eu=[a+e*b-k*c for a,b,c in zip(T,U,S7,strict=True)]
    R1=solve([[ev(B00,z),ev(B00,z)*z]for z in proper[:2]],
             [ev(eu,z)for z in proper[:2]])
    check(eu[7])
    for z in Uwhole:check(ev(eu,z)-ev(B00,z)*ev(R1,z))
    Q8=hull(X)
    tau=WS[5]*ev(T,s)*db(Q8,s)
    Gamma=[-ev(T,z)+tau/nz(w*db(Q8,z))if i!=1 else Z
           for i,(z,w) in enumerate(zip(X,wn,strict=True))]
    Xi=[-ev(U,z)for z in X]
    for j in range(14):
        check(dot(wo,[(O-z)**j for z in Cphys])+dot(wn,[z**j for z in X])-bb(Q(1,j+1)))
    for i in range(1,8):
        check(Gamma[i]+e*Xi[i]+ev(B00,X[i])*ev(R1,X[i]))
    for j in range(7):
        check(dot(wo,[v*(O-z)**j for v,z in zip(rho,Cphys,strict=True)])+
              dot(wn,[(ev(T,z)+g)*z**j for z,g in zip(X,Gamma,strict=True)]))
        check(dot(wo,[v*(O-z)**j for v,z in zip(Delta,Cphys,strict=True)])+
              dot(wn,[(ev(U,z)+g)*z**j for z,g in zip(X,Xi,strict=True)]))

    # True physical reverse rows, in the displayed chronological order.
    AR=[[Z],[s/2,s/2],solve(matrix(X[:3]),[xj**(j+1)/(j+1) for j in range(3)])]
    h=[Z,s**3/6]+[Z]*6
    H=[w*x for w,x in zip(wn,h,strict=True)]
    G0=wn[2]*AR[2][1]*h[1]
    amp=G0*ev(B00,xj)*db(Q6,xj)
    G=[Z,s*H[1]/2]+[amp/nz(ev(B00,z)*db(Q6,z)) for z in proper]
    tap=G[3]/nz(wn[3]*h[1])
    aq=solve(matrix([Z,xj,zj]),[zj**(j+1)/(j+1)-tap*s**j for j in range(3)])
    AR.append([aq[0],tap,aq[1],aq[2]])
    tap5=G[4]/nz(wn[4]*h[1])
    delta=3*(xj-2*s)*(xj-s)/s**2
    aq5=solve(matrix([Z,xj,zj,tj]),
              [tj**(j+1)/(j+1)-tap5*s**j+
               (delta*G[4]/wn[4]if j==3 else Z)for j in range(4)])
    AR.append([aq5[0],tap5,aq5[1],aq5[2],aq5[3]])
    assert all(0 not in AR[4][i] for i in range(4))
    assert all(len(row)==i+1 for i,row in enumerate(AR))
    assert all(0 not in AR[3][i]for i in (1,2,3))
    g=[G0/nz(w)for G0,w in zip(G,wn,strict=True)]
    W10=tr([H,G])
    W9=tr([H,G,[z*G0 for z,G0 in zip(X,G,strict=True)]])
    W8=tr([H,G,[z*G0 for z,G0 in zip(X,G,strict=True)],
                [z*z*G0 for z,G0 in zip(X,G,strict=True)]])
    for A,dim0 in ((W10,2),(W9,3),(W8,4)):
        assert form(A)[0]==dim0
        for i in range(dim0):
            c=[l[i]for l in A]
            check(dot(c,Gamma))
            check(dot(c,Xi))
    for j in range(3):
        for i,rr in enumerate(AR):
            check(wn[i]*dot(rr,[z**j*h0 for z,h0 in zip(X,h,strict=True)])-s**j*G[i])
    def local(v):
        return [wn[i]*dot(r,v) for i,r in enumerate(AR)]
    def dj(j):
        w0=local([z**j for z in X])
        return [v-w*z**(j+1)/(j+1)for v,w,z in zip(w0,wn[:5],X[:5],strict=True)]
    for j in (0,1):
        for v in dj(j):check(v)
    for v,h0 in zip(dj(2),H[:5],strict=True):check(v-h0)
    for W0,p_space in ((dj(3),W10),(dj(4),W9),(local(g),W9),
                        (dj(5),W8),(local([z*g0 for z,g0 in zip(X,g,strict=True)]),W8)):
        k=min(4,len(p_space[0]))
        A=[a[:k]for a in p_space[:5]]
        u0=solve(A[1:k+1],W0[1:k+1])
        for L,v in zip(A,W0,strict=True):check(dot(L,u0)-v)
    # Realize both original print vectors on a specific literal forward completion.
    # The unbuilt four reverse rows are set to zero only for this independent check.
    M=[[Z]*8 for _ in range(8)]
    for i,row in enumerate(AR):
        for j,cell in enumerate(row):M[i][j]=wn[i]*cell/nz(wn[j])
    assert all(0 in M[i][j]for i in range(8)for j in range(i+1,8))
    N=tr(M)
    Vn=[O-z for z in X]
    Pdc=decode(d)[:8]
    k6=[ev(T,z)+v for z,v in zip(X,Gamma,strict=True)]
    adtarget=[BB["comb0"]*p+ev(U,z)+v for p,z,v in zip(k6,X,Xi,strict=True)]
    pdn=[ev(Pdc,c)for c in Vn]
    k7=[(v-integ(Pdc,c)+dot(Ni,pdn)-k0*Pdc[6])/nz(Pdc[7])
        for v,c,Ni,k0 in zip(adtarget,Vn,N,k6,strict=True)]
    Aold=BB["Ac"]
    def Aapply(vo,vn):
        F=decode(vo)[:8]
        Z0=[a-ev(F,c)for a,c in zip(vn,Vn,strict=True)]
        return ([dot(L,vo)for L in Aold],
                [integ(F,c)+dot(L,Z0)+a*F[6]+b*F[7]for c,L,a,b in zip(Vn,N,k6,k7,strict=True)])
    oneold,onenew=[O]*12,[O]*8
    C0,C1=Aapply(oneold,onenew)
    for C,F in ((C0,Cphys),(C1,Vn)):
        for val,target in zip(C,F,strict=True):check(val-target)
    Qold,Qnew=Aapply([c*c for c in C0],[c*c for c in C1])
    d0=[c**3*(a-c**3/3)for a,c in zip(Qold,C0,strict=True)]
    d1=[c**3*(a-c**3/3)for a,c in zip(Qnew,C1,strict=True)]
    for v in d1:check(v)
    ap0,ap1=Aapply(d0,d1)
    rp0,rp1=Aapply([c**6 for c in C0],[c**6 for c in C1])
    rp0=[v-c**7/7 for v,c in zip(rp0,C0,strict=True)]
    rp1=[v-c**7/7 for v,c in zip(rp1,C1,strict=True)]
    for a,b in zip(rp0,rho,strict=True):check(a-b)
    for a,b in zip(rp1,k6,strict=True):check(a-b)
    di0=[a-BB["comb0"]*p for a,p in zip(ap0,rp0,strict=True)]
    di1=[a-BB["comb0"]*p for a,p in zip(ap1,rp1,strict=True)]
    for a,b in zip(di0,Delta,strict=True):check(a-b)
    for a,z,v in zip(di1,X,Xi,strict=True):check(a-ev(U,z)-v)
    for po,pn in ((rp0,rp1),(di0,di1)):
        for j in range(7):
            check(dot(wo,[a*(O-c)**j for a,c in zip(po,C0,strict=True)])+
                  dot(wn,[a*x0**j for a,x0 in zip(pn,X,strict=True)]))
    print(f"Seed {BB['case']}: five actual reverse rows through D5 and both marked taps; both true prints realized and all 14 physical moments independently read.")
    return dict(locals())
Attach=[old_new(BB) for BB in BRANCHES]
