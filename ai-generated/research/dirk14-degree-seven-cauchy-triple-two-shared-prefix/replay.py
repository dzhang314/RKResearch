from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from math import comb,prod
from pathlib import Path
from runpy import run_path

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-three-shared-live-triple-prefix"/"replay.py"
assert sha256(base.read_bytes()).hexdigest()=="aa597066ce3e113f437c072b8fd0885925b8ccdc188b7ca3f635f270e80af082"
with redirect_stdout(StringIO()):
    F=run_path(str(base))
Z,O,Q,bb,nz,check,dot,ev,integ,matrix,det,solve,form,tr,tree=[F[k]for k in
    ("Z","O","Q","bb","nz","check","dot","ev","integ","matrix","det","solve","form","tr","tree")]
def check(x):
    assert 0 in x and abs(x).upper()<bb("1e-45"),x
u,v,q,lam=F["u"],F["v"],F["q"],F["lam"]
J=F["J"]
def build(B,case):
    oldX=B["X"]
    ids=[0,1,2,4,3,5,6,7]
    X=[oldX[i]for i in ids]
    wn=[B["wn"][i]for i in ids]
    p,t,x=X[1:4]
    A0,A1,A2=B["AR"][:3]
    h1=B["h1"]
    g1,gq=B["g1"],B["gq"]
    de,be=B["delta"],B["beta"]
    V=[Z,p,t,x]
    vp=matrix(V)
    ma=solve(vp,[x**(i+1)/(i+1)for i in range(4)])
    ms=solve(vp,[Z,Z,Z,de])
    den=nz(O-h1*ms[1])
    gx=h1*ma[1]/den
    assert nz(gx)
    A3=[a+gx*d for a,d in zip(ma,ms,strict=True)]
    check(A3[1]*h1-gx)
    assert all(0 not in a for a in A3)
    AR=[A0,A1,A2,A3]
    assert all(len(row)==i+1 for i,row in enumerate(AR))
    kap=gx/(2*nz(B["gv"][4]))
    assert bb("-.952755")<kap<bb("-.952754")
    # Only the last original old clean row changes its print amplitude.
    last=solve(B["M3"],[j+kap*h for j,h in zip(J(q),B["R1"],strict=True)])
    A12,S3=B["rebuild"](q,[u,v],last)
    check(S3-kap*B["S1"])
    Aold=B["A"][:11]+[A12]
    Cold=B["CA"]
    for row,c in zip(Aold,Cold,strict=True):check(sum(row,start=Z)-c)
    actold=lambda X:[dot(L,X[:i+1])for i,L in enumerate(Aold)]
    @lru_cache(None)
    def phi(t):
        return [O]*12 if not t else [prod(L,start=O)for L in zip(*[actold(phi(a))for a in t],strict=True)]
    F8=[]
    for n in range(1,9):
        for T in tree["trees"](n):
            V=phi(T)
            f=[v-c**(n-1)*bb(Q(n,tree["den"](T))) for v,c in zip(V,Cold,strict=True)]
            if n<=7:
                for i in (0,7,9,10,11):check(f[i])
            F8.append(f)
    assert len(F8)==200
    C=B["Cphys"]
    DD=lambda k: [lam*a-x**(k+1)/(k+1)for a,x in zip(actold([z**k for z in C]),C,strict=True)]
    rho=DD(6)
    d=B["dvec"][0]
    ad=[lam*a for a in actold(d)]
    for vec in (rho,ad):
        for i in (0,7):check(vec[i])
        check(vec[11]-kap*vec[9])
        check(vec[10]-B["kz"]*vec[9])
        assert all(0 not in vec[i]for i in (9,10,11))
    ratio=ad[9]/rho[9]
    hi=[a-ratio*b for a,b in zip(ad,rho,strict=True)]
    check(dot(B["nu"],hi))
    frame=tr(B["F6"]+B["dvec"][:2]+[rho])
    n,rs,_,_=form(frame,k=7)
    assert n==7
    for f in F8:
        cf=solve([frame[i]for i in rs[:7]],[f[i]for i in rs[:7]])
        for L,a in zip(frame,f,strict=True):check(dot(L,cf)-a)
    def ref(f):
        fs=B["decode"](f)[:8]
        return [sum((x*comb(j,k)*(-1)**k for j,x in enumerate(fs)if j>=k),start=Z)for k in range(8)]
    T=ref(rho)
    steps=ref(hi)
    gam=[-ev(T,x)*(2 if i in (2,3,5)else 1)for i,x in enumerate(X)]
    for i in (2,3,5):assert nz(gam[i])
    locp=(1,4,7)
    H=[Z]*8
    H[1],H[4]=wn[1]*h1,-wn[4]*h1
    H[7]=-H[1]-H[4]
    G=[Z]*8
    G[1],G[2],G[3],G[4]=wn[1]*g1,wn[2]*gq,wn[3]*gx,-wn[4]*g1/2
    G[7]=-G[1]-G[4]
    sites=[p,t,x,X[5]]
    def car(i):return nz(prod(sites[i]-sites[j]for j in range(4)if j!=i))
    fac=gam[2]*G[2]*car(1)
    check(gam[3]*G[3]*car(2)-fac)
    G[5]=fac/nz(gam[5]*car(3))
    gm=solve([[v[i]for i in locp]for v in (wn,H,G)],[-B["W"][2]*ev(T,p),Z,fac/car(0)])
    for i,q0 in zip(locp,gm,strict=True):gam[i]=q0
    assert any(0 not in gm[0]-v for v in gm[1:])
    G1=[a*x for a,x in zip(G,X,strict=True)]
    G2=[a*x*x for a,x in zip(G,X,strict=True)]
    for v0 in (H,G,G1,G2):check(dot(v0,gam))
    WP=[H,G,G1,G2]
    assert form(WP)[0]==4
    h=[H[i]/wn[i]for i in range(8)]
    g=[G[i]/wn[i]for i in range(8)]
    act=lambda v:[dot(L,v[:i+1])for i,L in enumerate(AR)]
    D=lambda j:[wn[i]*(v-X[i]**(j+1)/(j+1))for i,v in enumerate(act([x**j for x in X]))]
    for j in (0,1):
        for v0 in D(j):check(v0)
    for a,b in zip(D(2),H[:4],strict=True):check(a-b)
    for a,b,c in zip(D(3),H[:4],G[:4],strict=True):check(a-be*b-de*c)
    for i,v0 in enumerate(act(h)):check(wn[i]*v0-G[i])
    for i,v0 in enumerate(act([u*x for u,x in zip(h,X,strict=True)])):check(wn[i]*v0-p*G[i])
    w9=tr(WP[:3])
    for v0 in (D(4),D(5),[wn[i]*a for i,a in enumerate(act(g))],
               [wn[i]*a for i,a in enumerate(act([t*x for t,x in zip(g,X,strict=True)]))]):
        c=solve(w9[1:4],v0[1:4])
        for L,y in zip(w9[:4],v0,strict=True):check(dot(L,c)-y)
    check_print=lambda q:0 in q and abs(q).upper()<bb("1e-45")
    wo=B["wo"]
    for j in range(14):check(dot(wo,[(O-x)**j for x in C])+dot(wn,[x**j for x in X])-O/(j+1))
    for pr,gg in zip((rho,ad),(gam,[ratio*u-ev(steps,x)for u,x in zip(gam,X,strict=True)]),strict=True):
        f=ref(pr)
        for j in range(7):
            assert check_print(dot(wo,[(O-x)**j*v for x,v in zip(C,pr,strict=True)])
                  +dot(wn,[(ev(f,x)+g)*x**j for x,g in zip(X,gg,strict=True)]))
            assert check_print(dot(wn,[g*x**j for x,g in zip(X,gg,strict=True)])+integ([Z]*j+f))
    print(f"Seed {case}: 200 original old rooted profiles, 14 scalar plus 14 print moments at the exact moved negative print amplitude.")
    print(f"Seed {case}: literal origin, p1, first shared q, second shared s, with all original D0..D5 and marked traces.")
    return dict(locals())
R=[build(B,i)for i,B in enumerate(F["BRANCHES"],1)]
print("Both genuine moved old ratios lie in (-.952755,-.952754), without a physical weight sign change.")
