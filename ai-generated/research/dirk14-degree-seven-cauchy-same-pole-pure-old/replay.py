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
r=bb(Q(1,20))
Ea,Ja=E(r),J(r)
H0=[H(f,r)for f in C]
JH=[H(f,r)for f in I]
pa=nz(det([Ja[:2],Ea[:2]]))
pb=-det([Ja[:2],H0[:2]])-det([JH[:2],Ea[:2]])
pc=det([JH[:2],H0[:2]])
disc=pb*pb-4*pa*pc
assert disc>0
roots0=[(-pb+i*disc.sqrt())/(2*pa)for i in (-1,1)]
aa=[z for z in roots0 if bb("-4.318")<z<bb("-4.316")]
assert len(aa)==1
alpha=aa[0]
FF=[alpha*x-y for x,y in zip(Ea,H0,strict=True)]
GG=[alpha*x-y for x,y in zip(Ja,JH,strict=True)]
check(GG[0]*FF[1]-GG[1]*FF[0])
check(det([FF[:2],Ea[:2]])+r*(r-O)/30)
rootfun=lambda u:7*u*u-7*u+2-20*u*(5*u*u-4*u+1)
lo,hi=Q(".08"),Q(".12")
sg=O if nz(rootfun(bb(lo)))>0 else -O
assert sg*nz(rootfun(bb(hi)))<0
nz(ev([bb(-27),bb(174),bb(-300)],box(lo,hi)))
while hi-lo>Q(1,10**114):
    m=(lo+hi)/2
    if sg*nz(rootfun(bb(m)))>0:lo=m
    else:hi=m
u=box(lo,hi)
check(rootfun(u))
U,Ju=E(u),J(u)
check(det(tr([FF,Ea,U,Ju])))
v=bb(Q(7,5))
V,Jv=E(v),J(v)
lam=bb(Q(3,4))
assert all(abs(x-y).lower()>bb(".02")for i,x in enumerate([Z,O,r,u,v])for y in [Z,O,r,u,v][i+1:])
print("Real interior Cauchy pole and two actual subsequent old detector squares.")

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
    heldroot(".25634863764",".25634863768"),
    heldroot(".28797196579",".28797196583"),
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
    assert bb("-.390")<vv<bb("-.389")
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
    assert bb("-.004589")<A10[8]<bb("-.004588")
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
    assert bb("-.000003")<U0<bb("-.000001")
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
    assert bb("-.000280")<f9<bb("-.000278")
    check(phi(T)[9]-r**5/5)
    assert any(0 not in f[8]for f in F7)
    for f in F7:check(f[9])
    print(f"Seed {case}: 200 literal old rooted profiles, live causal ninth tap into the truly pure tenth, distinct true first copy.")
    print(f"Seed {case}: full degree-seven decoder, ranks 4/5/8, both mixed zeros; both actual last print pairs zero.")
    return dict(locals())
BRANCHES=[build(z,i)for i,z in enumerate(roots,1)]
