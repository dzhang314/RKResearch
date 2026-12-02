#!/usr/bin/env python3
"""Outward real old and first-four reverse fixture for a genuinely proper overlap."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import prod
from pathlib import Path
from flint import arb as Ball,ctx
from sympy import Poly,QQ,Rational as Q,expand,jacobi,symbols

ctx.dps=205
Z,O=Ball(0),Ball(1)
base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-zero-sixth-print"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "d924821b8c05e6c3d8d811df5370862ede8efedb118c6de0487909038f70eb72"
)
spec=spec_from_file_location("source",base/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)


def B(x): return Ball(str(x))
def nz(x):
    assert 0 not in x,x
    return x
def contains(x,y): assert 0 in x-y,(x,y)
def sign(x): return 1 if x>0 else -1 if x<0 else 0
def dot(a,b): return sum((x*y for x,y in zip(a,b)),Z)


def bounds(a,b):
    l,r=B(a),B(b)
    return (l+r)/2+Ball(0,((r-l)/2).upper())


def ev(p,x):
    z=Z
    for v in p[::-1]:
        z=z*x+v
    return z


def hull(nodes):
    p=[O]
    for x in nodes:
        q=[Z]*(len(p)+1)
        for i,z in enumerate(p):
            q[i]-=x*z
            q[i+1]+=z
        p=q
    return p


def integ(p,k=0):
    return sum((a/(j+k+1)for j,a in enumerate(p)),Z)


def der(p):
    return [a*j for j,a in enumerate(p) if j]


def solve(A,b):
    n=len(b)
    assert len(A)==n and all(len(v)==n for v in A)
    M=[list(v)+[bb]for v,bb in zip(A,b)]
    for j in range(n):
        ks=[i for i in range(j,n)if 0 not in M[i][j]]
        assert ks,("pivot",n,j)
        i=max(ks,key=lambda i:abs(M[i][j]).lower())
        M[j],M[i]=M[i],M[j]
        v=M[j][j]
        for k in range(j+1,n+1):M[j][k]/=v
        for i in range(n):
            if i!=j:
                w=M[i][j]
                for k in range(j+1,n+1):M[i][k]-=w*M[j][k]
    x=[r[-1]for r in M]
    for row,rhs in zip(A,b):contains(dot(row,x),rhs)
    return x


def bracket(f,a,b,steps=165):
    sa,sb=sign(f(B(a))),sign(f(B(b)))
    assert sa*sb==-1,(a,b)
    for _ in range(steps):
        m=(a+b)/2
        sm=sign(f(B(m)))
        assert sm
        if sa==sm:a=m
        else:b=m
    assert sign(f(B(a)))*sign(f(B(b)))==-1
    return bounds(a,b)


def scaled_old(index=2, interval=(Q(31,100),Q(8,25))):
    e=old.fixture()
    t=old.t
    J6=Poly(expand(jacobi(6,1,1,2*t-1)),t,domain=QQ)
    S0=Poly((t-1)*J6.as_expr(),t,domain=QQ)
    assert S0.integrate().eval(1)==Q(-1,8)
    assert all((S0*Poly(t**j,t,domain=QQ)).integrate().eval(1)==0 for j in range(1,7))
    rt=J6.intervals(eps=Q(1,10**164))
    assert len(rt)==6 and all(0<a<b<1 and m==1 for (a,b),m in rt)
    ea,eb=rt[index][0]
    refl=bounds(ea,eb)
    if index==2:
        assert B("0.3953")<refl<B("0.3954")
    scale=O-refl
    assert 0<scale<1
    jc=[B(x)for x in J6.all_coeffs()[::-1]]
    ya,yb=e["K"].refine_root(e["lo"],e["hi"],eps=Q(1,10**164))
    y=bounds(ya,yb)
    K,one,zero=(e[k]for k in ("fld","O","Z"))
    lift=lambda x:ev([B(q)for q in x.to_list()[::-1]],y)
    co,ho,go,A0=(e[k][:10]for k in ("c","h","g","rows"))
    first= [list(row)for row in zip(*e["features"](5))][:10]
    d=[x**3*a for x,a in zip(co,ho)]
    def part(v):
        G,p=old.gauss([C+[z]for C,z in zip(first,v)],one,zero)
        assert p==list(range(10))
        return Poly.from_list([K.to_sympy(C[-1])for C in G[:6]][::-1],t,domain=K)
    Q6=Poly(t**6,t,domain=K)-part([x**6 for x in co])
    Dd=part(d)
    assert all(not p.rep.eval(x)for p in (Q6,Q6.integrate(),Dd)for x in (zero,one,co[9]))
    ad=old.dot(A0[9],d,zero)
    assert Dd.integrate().rep.eval(co[9])==ad and ad
    conv=lambda p:[lift(q)for q in p.rep.to_list()[::-1]]
    q6,q7,d5,d6=map(conv,(Q6,Q6.integrate(),Dd,Dd.integrate()))
    sf=lambda u:-scale*u*ev(jc,O-scale*u)
    Aamp=lift(ad)/nz(sf(y))
    T=lambda u:Aamp*sf(u)
    def dT(u):
        a=O-scale*u
        return Aamp*(-scale*ev(jc,a)+scale*scale*u*ev(der(jc),a))
    eq=lambda u:ev(q6,u)*(ev(d6,u)-T(u))-ev(d5,u)*ev(q7,u)
    l,r=interval
    x=bracket(eq,l,r)
    nz(ev(q6,x))
    nz(ev(der(q6),x)*(ev(d6,x)-T(x))+
       ev(q6,x)*(ev(d5,x)-dT(x))-ev(der(d5),x)*ev(q7,x)-ev(d5,x)*ev(q6,x))
    oc,h,g=([lift(v)for v in seq] for seq in (co,ho,go))
    oc[0],oc[7]=Z,O
    rows=[[lift(v)for v in a]for a in A0]
    def ps(k):return [x**k for x in oc]
    def hp(k):return [x**k*a for x,a in zip(oc,h)]
    def feat(k):return [ps(j)for j in range(k+1)]+[hp(0),hp(1),hp(2),g]
    def append(z,last=False):
        for a in oc:nz(z-a)
        oc.append(z); h.append(Z); g.append(Z)
        feats=feat(6)+([hp(3)] if last else [])
        b=[z**(j+1)/(j+1)for j in range(7)]+[Z]*4+([T(z)] if last else [])
        rows.append(solve(feats,b))
        contains(dot(rows[-1],hp(3)),T(z))
    append(x)
    append(B(Q(1,3)),last=True)
    # Actual scaling of the matrix and low defect vectors, not clocks alone.
    oc=[scale*x for x in oc]
    h=[scale**3*x for x in h]
    g=[scale**5*x for x in g]
    rows=[[scale*v for v in row]for row in rows]
    P=scale**7*Aamp
    S=lambda X:P*(X-O)*ev(jc,X)
    I_S=-P/8
    nz(I_S)
    ps=lambda k:[x**k for x in oc]
    hp=lambda k:[x**k*a for x,a in zip(oc,h)]
    d=hp(3)
    copy=(0,7,9,10,11)
    features=[ps(j)for j in range(8)]+[hp(0),hp(1),hp(2),g]
    dec=solve([list(row)for row in zip(*features)],d)[:8]
    nz(dec[-1])
    for i in copy:
        assert 0< O-oc[i] <=O
        contains(dot(rows[i],d),S(O-oc[i]))
        for k in range(7):contains(dot(rows[i],ps(k)),oc[i]**(k+1)/(k+1))
        for v in features[8:]:contains(dot(rows[i],v),Z)
    ox=[O-oc[i]for i in copy]
    ox[0],ox[1]=O,refl
    assert all(0<v<=1 for v in ox)
    assert [len(a)for a in rows]==list(range(1,13))

    @lru_cache(None)
    def phi(T):
        if not T:return tuple([O]*12)
        U=([dot(a,phi(C))for a in rows]for C in T)
        return tuple(prod(v,start=O)for v in zip(*U))
    total=0
    for j in range(1,9):
        for T0 in old.prior.trees(j):
            v=phi(T0)
            for i in copy if j<=7 else (0,7):
                w=oc[i]**(j-1)/(old.prior.den(T0)//j)
                contains(v[i],w)
                assert abs(v[i]-w).upper()<B("1e-32")
            total+=1
    assert total==200
    print("Scaled old Jacobi root and live true row-eleven contact. All five original A(d) prints matched, sixth prints zero.",flush=True)
    print("Literal 12-row old decoder and 200 independent rooted profile enclosures; no old measured X=0.",flush=True)
    return locals()


def proper_prefix():
    u=scaled_old()
    ox=u["ox"]
    B5=hull(ox)
    # r=1/7, s=3/7 are first two proper off rows; q=1 is the shared row.
    q,r,s=O,B(Q(1,7)),B(Q(3,7))
    mu=[integ(B5,j+1)for j in range(8)]
    coeff=[[mu[j+2]-(r+s)*mu[j+1]+r*s*mu[j] for j in range(k,k+5)]for k in (0,1)]
    coeff.append([(r*r-r*s+s*s)*mu[j+1]-r*s*(r+s)*mu[j]for j in range(5)])
    a3=B(Q(-7,5))
    C4=solve([v[:3]for v in coeff],[-v[4]-a3*v[3]for v in coeff])+[a3,O]
    qs=[bracket(lambda x:ev(C4,x),Q(a),Q(b),125)for a,b in [
        ("0.0686","0.0687"),("0.1713","0.1715"),("0.4975","0.4976"),("0.6624","0.6626")
    ]]
    assert all(v>0 and v<1 for v in qs)
    proper=[r,s]+qs
    sites=ox+[Z]+proper
    for i,v in enumerate(sites):
        for w in sites[:i]:nz(v-w)
    weights=[]
    for i,z in enumerate(sites):
        v=hull(sites[:i]+sites[i+1:])
        weights.append(nz(integ(v)/nz(ev(v,z))))
    for k in range(14):contains(dot(weights,[z**k for z in sites]),O/(k+1))
    X=[Z,q]+proper
    w=[weights[5],weights[0]/2]+weights[6:]
    bo=[weights[0]/2]+weights[1:5]
    assert len(X)==len(w)==8 and len(weights)==12
    theta=[Z,Z]+[O/(nz(ev(B5,x))*prod(nz(x-y)for j,y in enumerate(proper)if i!=j))
                  for i,x in enumerate(proper)]
    h=[theta[i]/w[i]for i in range(8)]
    L=[[Z],[q/2,q/2]]
    def read(i,pr):
        return solve([[x**j for x in X[:i+1]]for j in range(i+1)],pr)
    L.append(read(2,[r,r**2/2,r**3/3]))
    h0=nz(h[2])
    arq=nz(L[2][1])
    contains(arq,r**3/(6*q*(r-q)))
    d3r=dot(L[2],[x**3 for x in X])-r**4/4
    contains(d3r,r**3*(r-2*q)/12)
    marked=arq/h0
    d3ratio=d3r/h0
    L.append(read(3,[s,s**2/2,s**3/3,s**4/4+d3ratio*h[3]]))
    contains(L[3][1],marked*h[3])
    contains(s**3*(2*r-s)*h0,r**3*(2*s-r)*h[3])
    for i in range(4):
        for j in range(3):
            val=w[i]*(dot(L[i],[x**j for x in X])-X[i]**(j+1)/(j+1))
            target=w[1]*q**3/6 if (i,j)==(1,2) else Z
            contains(val,target)
    # Two genuine applied reads have the original off-cofactor ratio.
    H=w[1]*q**3/6
    for i in (2,3):
        S_i=(H/w[1])*w[i]*L[i][1]
        D3_i=w[i]*(dot(L[i],[x**3 for x in X])-X[i]**4/4)
        contains(S_i, H*marked*theta[i]/w[1])
        contains(D3_i, d3ratio*theta[i])
    nz(H); nz(marked); nz(d3ratio)
    nz(-u["I_S"]/w[0])
    for v in theta[2:]:nz(v)
    print("Four simple real filler clocks, true degree-13 scalar rule, 12 measured labels and one live proper physical split.",flush=True)
    print("Literal first four reverse rows: origin, proper shared trapezoid, then two off rows with true D2/S/D3 cofactor actions.",flush=True)
    return locals()


def check_factor():
    x,r,s,q,mu0,mu1=symbols("x r s q mu0 mu1")
    e=s*s*(2*r-s)*(mu1-r*mu0)-r*r*(2*s-r)*(mu1-s*mu0)
    assert expand(e-(r-s)*((r*r-r*s+s*s)*mu1-r*s*(r+s)*mu0))==0
    J=lambda p,u:Poly(p,x).integrate().eval(u)
    assert expand(J(x*(x-q)*(x-r),r)-r**3*(2*q-r)/12)==0
    assert expand(J(x*(x-r),r)+r**3/6)==0


if __name__=="__main__":
    check_factor()
    proper_prefix()
