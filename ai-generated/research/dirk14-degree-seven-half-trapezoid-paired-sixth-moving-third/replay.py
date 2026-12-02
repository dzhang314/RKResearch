#!/usr/bin/env python3
"""Outward IVT for actual third marked read with restored paired sixth prints."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import prod
from pathlib import Path
from flint import arb as A, ctx
from sympy import Matrix, Rational as Q

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-paired-sixth-order12"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "65ca054410884de800f2f6bda8f5022c4e42efde06857dab9ac6391901f31fb2"
)
spec=spec_from_file_location("paired_order12",base/"replay.py")
fixed=module_from_spec(spec)
spec.loader.exec_module(fixed)

ctx.dps=215
Z,O=A(0),A(1)
a=lambda n:A(str(n))
def nz(x):
    assert 0 not in x,x
    return x

def sig(x):
    assert 0 not in x,x
    return 1 if x>0 else -1

def cut(x,y):
    return a((x+y)/2)+A(0,a((y-x)/2).upper())

def ev(p,x):
    z=Z
    for y in reversed(p):
        z=z*x+y
    return z

def dot(x,y):
    return sum((u*v for u,v in zip(x,y)),Z)

def hull(xs):
    p=[O]
    for x in xs:
        q=[Z]*(len(p)+1)
        for j,u in enumerate(p):
            q[j]-=x*u
            q[j+1]+=u
        p=q
    return p

def ints(p,s=0):
    return sum((v/(j+s+1) for j,v in enumerate(p)),Z)

def only(xs,i):
    return xs[:i]+xs[i+1:]

def dif(xs,i):
    return prod((xs[i]-u for u in only(xs,i)),start=O)

def card(xs,i):
    return [u/nz(dif(xs,i)) for u in hull(only(xs,i))]

def J(p,x):
    return sum((v*x**(j+1)/(j+1) for j,v in enumerate(p)),Z)

def cut0(x):
    assert 0 in x,x

def det3(rows):
    a,b,c=rows
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def solve(F,rhs):
    n=len(F)
    R=[list(v)+[b] for v,b in zip(F,rhs)]
    for j in range(n):
        ix=[i for i in range(j,n) if 0 not in R[i][j]]
        assert ix,(j,R)
        i=max(ix,key=lambda k:abs(R[k][j]).lower())
        R[j],R[i]=R[i],R[j]
        q=nz(R[j][j])
        R[j]=[u/q for u in R[j]]
        for i in range(n):
            if i!=j:
                q=R[i][j]
                R[i]=[u-q*v for u,v in zip(R[i],R[j])]
    out=[v[-1] for v in R]
    for u,v in zip(F,rhs):
        cut0(dot(u,out)-v)
    return out


def setup():
    e=fixed.literal()
    c,who,rho,D=(e[k] for k in ("c","pure","rho","D"))
    old=[a(1-c[i]) for i in who]
    oldrho=[a(rho[i]) for i in who]
    tr=[a(v) for v in D*Matrix(rho)]
    tr1=[a(v) for v in D[:,11]]
    b=hull(old)
    return locals()


def geometry(st,t):
    old,oldrho,tr,tr1,b=(st[k] for k in ("old","oldrho","tr","tr1","b"))
    xs=[Z,a(Q(1,7)),a(Q(2,7)),t,a(Q(4,7)),a(Q(5,7)),a(Q(6,7))]
    V=hull(old+xs)
    massdiv=nz(ints(V))
    x7=ints(V,1)/massdiv
    xs.append(x7)
    sites=old+xs
    masses=[ints(card(sites,i)) for i in range(13)]
    wo,w=masses[:5],masses[5:]
    for v in masses:
        nz(v)
    labels=xs[1:]
    Bp=[ev(b,v) for v in labels]
    theta=[1/nz(v*dif(labels,i)) for i,v in enumerate(Bp)]
    # Weighted proper cardinal injection of the old printed values and
    # of a change by xi in the last physical old printed value.
    wf,xf=[Z],[Z]
    for i in range(7):
        L=card(labels,i)
        v=nz(w[i+1])
        wf.append(-dot([ev(L,s) for s in old],[p*z for p,z in zip(wo,oldrho)])/v)
        xf.append(-ev(L,old[-1])*wo[-1]/v)
    sf=[w[0]*dif(xs,0)/nz(wi*dif(xs,i)) for i,wi in enumerate(w)]
    R0=[v-ev(tr,1-x) for v,x in zip(wf,xs)]
    R1=[v-ev(tr1,1-x) for v,x in zip(xf,xs)]
    moments=lambda v:[sum((th*x**j*y for th,x,y in zip(theta,labels,v[1:])),Z)
                      for j in range(4)]
    C=list(map(list,zip(*(moments(v) for v in (R0,sf,R1)))))
    cc=[(-1)**i*det3(only(C,i)) for i in range(4)]
    P=lambda r:ev(cc,r)
    Pd=lambda r:ev([j*v for j,v in enumerate(cc) if j],r)
    return locals()


def read_rows(st,r):
    xs,w,theta=(st[k] for k in ("xs","w","theta"))
    h=[Z]+[z*(x-r)/q for z,x,q in zip(theta,xs[1:],w[1:])]
    scale=xs[1]**3/(6*nz(h[1]))
    h=[scale*v for v in h]
    def base_row(i,K=Z):
        u=xs[i]
        p=xs[:i+1]
        L=[card(p,j) for j in range(i+1)]
        if i==1:
            return [J(v,u) for v in L]
        elif i==2:
            return [J(v,u)+h[i]*v[2] for v in L]
        return [J(v,u)+h[i]*(v[2]+K*v[3]) for v in L]
    R=[base_row(i) for i in (1,2)]
    k3=[]; s0=[]
    for i,v in enumerate(R,start=1):
        k3.append((dot(v,[x**3 for x in xs])-xs[i]**4/4)/nz(h[i]))
        s0.append(dot(v,h)/nz(h[i]))
    ph=lambda x:(x-xs[1])/nz(xs[2]-xs[1])
    acl=lambda z0,y:y[0]+(y[1]-y[0])*ph(z0)
    kappa=lambda t:acl(t,k3)
    f=lambda t:acl(t,s0)
    row3=base_row(3,kappa(xs[3]))
    F=dot(row3,h)/nz(h[3])-f(xs[3])
    U=[[x**j for x in xs[:5]] for j in range(4)]+[h[:5]]
    return locals()


def bracket(f,l,u,nb):
    sl,su=sig(f(a(l))),sig(f(a(u)))
    assert sl*su==-1,(l,u)
    for _ in range(nb):
        z=(l+u)/2
        if sig(f(a(z)))==sl:
            l=z
        else:
            u=z
    return l,u,sl,su


def literal():
    st=setup()
    def fixed_t(t):
        e=geometry(st,a(t))
        l,r,*_=bracket(e["P"],Q(471,1000),Q(473,1000),236)
        u=cut(l,r)
        f=read_rows(e,u)["F"]
        return l,r,f
    L,U=Q(983,1000),Q(984,1000)
    # Exact rational outer endpoints. At the end, prove the required uniform
    # unique inner branch; no global continuity is assumed during this search.
    l1,r1,fl=fixed_t(L)
    l2,r2,fr=fixed_t(U)
    sL,sU=sig(fl),sig(fr)
    assert sL*sU==-1
    for _ in range(132):
        m=(L+U)/2
        lm,rm,fm=fixed_t(m)
        if sig(fm)==sL:
            L,l1,r1,fl=m,lm,rm,fm
        else:
            U,l2,r2,fr=m,lm,rm,fm
    assert sig(fl)==sL and sig(fr)==sU
    pL=min(l1,l2)-Q(1,10**19)
    pU=max(r1,r2)+Q(1,10**19)
    T,P=cut(L,U),cut(pL,pU)
    e=geometry(st,T)
    assert sig(e["P"](a(pL)))*sig(e["P"](a(pU)))==-1
    nz(e["Pd"](P))
    assert Q(983,1000)<L<U<Q(984,1000) and U-L<Q(1,10**42)
    assert Q(471,1000)<pL<pU<Q(473,1000)
    print("Exact nested rational IVT: strict opposite third reads on one uniformly simple pole branch.",flush=True)

    xs,w,theta,C,sites,masses=(e[k] for k in ("xs","w","theta","C","sites","masses"))
    Qg=lambda r:[r**j for j in range(4)]
    # Three actual moment rows solve for tau, xi and the live amplitude; cubic
    # determinant zero forces the fourth, because this pivot is unit.
    z=[row[1:]+[-v] for row,v in zip(C,Qg(P))]
    use=next(ids for ids in combinations(range(4),3) if 0 not in det3([z[i] for i in ids]))
    tau,xi,alpha=solve([z[i] for i in use],[-C[i][0] for i in use])
    nz(alpha)
    nz(xi)
    assert all(abs(x-P)>a(Q(9,100)) for x in xs[1:])
    assert all(abs(u-v)>a(Q(1,200)) for i,u in enumerate(sites) for v in sites[:i])
    assert all(abs(x)>a(Q(1,2000)) for x in masses)
    for j in range(14):
        cut0(dot(masses,[x**j for x in sites])-O/(j+1))
    rho=e["oldrho"][:-1]+[e["oldrho"][-1]+xi]
    k6=[u+tau*v+xi*y for u,v,y in zip(e["wf"],e["sf"],e["xf"])]
    R=[u+tau*v+xi*y for u,v,y in zip(e["R0"],e["sf"],e["R1"])]
    for j in range(7):
        cut0(dot(e["wo"],[x**j*p for x,p in zip(e["old"],rho)])+
             dot(w,[x**j*p for x,p in zip(xs,k6)]))
    for j in range(4):
        cut0(dot([x**j*v for x,v in zip(xs[1:],theta)],R[1:])-alpha*P**j)
    g=read_rows(e,P)
    h,rr,ar3,U=(g[k]for k in ("h","R","row3","U"))
    H=[k*j for k,j in zip(w,h)]
    for j in range(5):
        cut0(dot(H[1:],[x**j*b for x,b in zip(xs[1:],e["Bp"])]))
    for j in range(3):
        cut0(dot(H,[x**j*v for x,v in zip(xs,R)]))
    K=g["kappa"]; S=g["f"]
    ar4=solve(U,[xs[4],xs[4]**2/2,xs[4]**3/3+h[4],
                  xs[4]**4/4+h[4]*K(xs[4]),h[4]*S(xs[4])])
    rows=[[Z]]+rr+[ar3,ar4]
    for i,row in enumerate(rows):
        assert len(row)==i+1
        for j in range(4):
            v=dot(row,[x**j for x in xs])-xs[i]**(j+1)/(j+1)
            cut0(v-(Z if j<=1 else h[i]*(O if j==2 else K(xs[i]))))
        cut0(dot(row,h)-h[i]*S(xs[i]))
        if i:
            nz(h[i])
    print("Thirteen live scalar sites, actual seven complete sixth-print moments, and nonpolar physical H pencil.",flush=True)

    # Genuinely move the old last physical row, not just its decoded print.
    f=st["e"]
    prior=fixed.old.fixture(Q(2,5),rho12=Q(1),check=False)
    scale=Q(4,5)
    drow=[a((scale*p-q)/scale**7) for p,q in zip(prior["A"][-1],f["A"][-1])]
    oldrows=[[a(v) for v in row] for row in f["A"]]
    oldrows[-1]=[u+xi*v for u,v in zip(oldrows[-1],drow)]
    nz(oldrows[-1][-1])
    po,ho,go=([a(v) for v in f[k]] for k in ("c","h","g"))
    pd=[x**3*v for x,v in zip(po,ho)]
    for j in range(6):
        cut0(dot(oldrows[-1],[x**j for x in po])-po[-1]**(j+1)/(j+1))
    for v in ([x**j*u for x,u in zip(po,ho)] for j in range(3)):
        cut0(dot(oldrows[-1],v))
    cut0(dot(oldrows[-1],go))
    cut0(dot(oldrows[-1],[x**6 for x in po])-po[-1]**7/7-xi)
    cut0(dot(oldrows[-1],pd)-a(fixed.eta)*xi)
    oldapi=fixed.prior
    qold=f["A"]
    @lru_cache(None)
    def phiq(t):
        us=[oldapi.act(qold,phiq(u)) for u in t]
        return [prod((v[j] for v in us),start=Q(1)) for j in range(12)]
    @lru_cache(None)
    def phir(t):
        us=[[dot(row,phir(u)) for row in oldrows] for u in t]
        return [prod((v[j] for v in us),start=O) for j in range(12)]
    orig_count=0
    dp=f["dd"]
    D=f["D"]
    for n in range(1,9):
        for tt in oldapi.trees(n):
            orig_count+=1
            val=phir(tt)
            base=phiq(tt)
            for j in range(11):
                cut0(val[j]-a(base[j]))
            target=a(base[-1])
            if n==8 and len(tt)==1:
                child=tt[0]
                beta=(D*Matrix(phiq(child)))[7]/dp[7]
                gamma=Q(1,oldapi.den(child)//7)
                target+=a(gamma+fixed.eta*beta)*xi
            cut0(val[-1]-target)
            if n<=7:
                for j in f["pure"]:
                    cut0(val[j]-po[j]**(n-1)/(oldapi.den(tt)//n))
    assert orig_count==200
    print("Moved old last row and all 200 original old profiles enclose their exact formulas.",flush=True)
    print("Five literal reverse rows (origin plus four proper) pay their actual primitive and first marked reads.",flush=True)

    # Exact next fixed-geometry gate, not part of the positive prefix.
    pd=f["d"]
    uv=[list(D*Matrix(v)) for v in (pd,[u*x for u,x in zip(pd,f["c"])])]
    LF=[[ev([a(v) for v in z],1-x) for x in xs] for z in uv]+[R]
    Ch=[x*y for x,y in zip(xs,h)]
    F8=[]
    for more in ([w[i]*(dot(row,[x**4 for x in xs])-xs[i]**5/5) for i,row in enumerate(rows)],
                 [w[i]*dot(row,Ch) for i,row in enumerate(rows)]):
        tail=solve([v[5:] for v in LF],[-dot(v,more) for v in LF])
        F8.append(more+tail)
    j=5
    row=solve([[x**k for x in xs[:j+1]] for k in range(5)]+[h[:j+1]],[
        xs[j],xs[j]**2/2,xs[j]**3/3+h[j],xs[j]**4/4+h[j]*K(xs[j]),
        xs[j]**5/5+F8[0][j]/w[j],h[j]*S(xs[j])])
    next_residual=dot(row,Ch)-F8[1][j]/w[j]
    assert a(Q(1200,10**8))<next_residual<a(Q(1202,10**8))
    print("Separate fixed-geometry next original fifth read has strict defect in (1200,1202)/10^8.",flush=True)
    return locals()


if __name__=="__main__":
    literal()
