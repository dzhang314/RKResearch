#!/usr/bin/env python3
"""Actual h3 fourth-to-fifth charged inverse-zero gate."""
from fractions import Fraction as Q
from math import comb,isqrt
from itertools import permutations
from hashlib import sha256
from sys import argv

assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])

def trim(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    return p
def add(a,b):
    q=[0]*max(len(a),len(b))
    for i,v in enumerate(a):q[i]+=v
    for i,v in enumerate(b):q[i]+=v
    return trim(q)
def sc(a,k):return trim(k*v for v in a)
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
    if not a or not b:return []
    z=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):z[i+j]+=u*v
    return trim(z)
def pw(a,n):
    z=[1]
    for _ in range(n):z=mul(a,z)
    return z
def ev(a,r):
    z=0
    for v in reversed(a):z=z*r+v
    return z
def prim(a):return [0]+[Q(v,j+1) for j,v in enumerate(a)]
def qr(a,b,p=None):
    no=(lambda z:trim(z)) if p is None else (lambda z:trim(v%p for v in z))
    aa=no(a);bb=no(b)
    assert bb
    out=[0]*max(0,len(aa)-len(bb)+1)
    while len(aa)>=len(bb):
        j=len(aa)-len(bb)
        if p is None:
            c,e=divmod(aa[-1],bb[-1]);assert e==0
        else:c=aa[-1]*pow(bb[-1],-1,p)%p
        out[j]=c;aa=no(sub(aa,[0]*j+sc(bb,c)))
    return no(out),aa
def gcd(a,b,p):
    while b:a,b=b,qr(a,b,p)[1]
    return sc([v*pow(a[-1],-1,p)%p for v in a],1)

r=[0,1];H=[1,-4,1];v=[0,-1,-1];M=[5,-14,5]
a=mul(pw(r,3),[2,-1]);b=[-1,2]
d=mul(mul(mul(pw(r,3),[-2,1]),[1,2,1]),M)

# Original first-three primitive H^4*Phi(v/H)=d*Phi(1).
assert add(add(sc(pw(v,4),3),sc(mul(mul([1,1],pw(v,3)),H),-4)),
           sc(mul(mul(r,pw(v,2)),pw(H,2)),6)) == mul(d,b)

P=[[] for _ in range(5)]; R=[[] for _ in range(5)]
for j in range(5):
    pj,e=qr(sub(a,mul(b,pw(r,j))),[-1,1])
    qj,f=qr(sub(d,mul(pw(H,4-j),pw(v,j))),[-1,1])
    assert not e and not f
    P[4-j]=[(j,pj)]
    R[4-j]=[(j,qj)]

def ord_at(a,t):
    A=trim(sum(a[j]*comb(j,i)*t**(j-i) for j in range(i,len(a)))
           for i in range(len(a)))
    return next(i for i,v in enumerate(A) if v!=0)

def val(L,t):return [min(ord_at(g,t) for j,g in a if g) for a in L]
def deg(L):return [max(len(g)-1 for j,g in a if g) for a in L]

def bound(a,b,f):
    m,n=len(a)-1,len(b)-1
    rows=[[None]*j+a[::-1]+[None]*(n-j-1) for j in range(n)]
    rows += [[None]*j+b[::-1]+[None]*(m-j-1) for j in range(m)]
    cur={0:0}
    for row in rows:
        nxt={}
        for mask,s in cur.items():
            for j,w in enumerate(row):
                if w is None or (mask>>j)&1:continue
                k=mask|(1<<j)
                nxt[k]=f(nxt.get(k,s+w),s+w)
        cur=nxt
    return cur[(1<<(n+m))-1]

def combine(pol,c,p):
    a=[]
    for j,q in pol:a=add(a,sc(q,c[j]))
    return trim(v%p for v in a)

def syl_det(b,c,p):
    assert len(b)==len(c)==5
    rows=[[0]*k+b[::-1]+[0]*(3-k) for k in range(4)]
    rows+=[[0]*k+c[::-1]+[0]*(3-k) for k in range(4)]
    val=1
    for j in range(8):
        k=next((k for k in range(j,8) if rows[k][j]%p),None)
        if k is None:return 0
        if k!=j:
            rows[k],rows[j]=rows[j],rows[k]
            val=-val
        d=rows[j][j]%p
        val=val*d%p;dinv=pow(d,-1,p)
        for i in range(j+1,8):
            a=rows[i][j]*dinv%p
            if a:
                for z in range(j+1,8):rows[i][z]=(rows[i][z]-a*rows[j][z])%p
    return val

def res_direct(A,B,degmax,p):
    ans=[];prod=[1]
    for t in range(degmax+1):
        left=[ev(x,t)%p for x in A]
        right=[ev(x,t)%p for x in B]
        d=syl_det(left,right,p)
        correction=(d-ev(ans,t))*pow(ev(prod,t)%p,-1,p)%p
        ans=trim(v%p for v in add(ans,sc(prod,correction)))
        prod=trim(v%p for v in mul(prod,[-t,1]))
    return ans

def res_fast(A,B,degmax,p):
    from flint import nmod_mpoly_ctx
    C=nmod_mpoly_ctx.get(["w","r"],p)
    a,b=[C.from_dict({(j,k):int(v) for j,row in enumerate(U)
                     for k,v in enumerate(row) if v}) for U in (A,B)]
    assert a.degrees()[0]==b.degrees()[0]==4
    c=a.resultant(b,"w")
    assert c.degrees()==(0,degmax)
    z=c.to_dict()
    return trim(int(z.get((0,j),0)) for j in range(degmax+1))

def fixed_roots(p):
    D=[1,-27,225,-825,1485,-1287,429]
    roots=[u for u in range(p) if ev(D,u)%p==0]
    assert len(roots)==6 and not ({0,1}&set(roots))
    F=[1]
    for t in roots:F=trim(v%p for v in mul(F,[-t,1]))
    assert [429*v%p for v in F]==[v%p for v in D]
    return roots

def f_coeffs(roots,t,alpha,p):
    f=[1]
    for v in roots:
        if v not in (t,alpha):f=trim(v%p for v in mul(f,[-v,1]))
    assert len(f)==5 and f[-1]==1
    if direct: return [sum(f[i]*comb(i,j) for i in range(j,5))*pow(alpha-1,j,p)%p for j in range(5)]
    g=[]
    for v in reversed(f):g=trim(z%p for z in add(mul(g,[1,alpha-1]),[v]))
    return g+[0]*(5-len(g))


# The prior ratio resultant uses A instead of its reciprocal w.
P=P[::-1];R=R[::-1]
assert val(P,0)==val(R,0)==[0,1,2,3,3]
assert val(P,-1)==[1,0,1,0,1] and val(R,-1)==[0,1,2,2,2]
assert deg(P)==[3,3,3,3,4] and deg(R)==[7]*5
S_orders=(bound(val(P,0),val(R,0),min),
          bound(val(P,-1),val(R,-1),min),
          bound(deg(P),deg(R),max))
assert S_orders==(12,2,44)
for i in range(5):
    pp,qq=P[i][0][1],R[i][0][1]
    assert ev(sub(qq,sc(pp,27)),2)==0
    assert ev(qq,Q(1,2))==0
    assert ord_at(sub(qq,sc(pp,8)),1)>=1
assert ord_at(P[0][0][1],1)>=2
assert ord_at(sub(R[0][0][1],sc(P[0][0][1],8)),1)>=3

def remove(a,p):
    assert len(a)==45 and not any(a[:12])
    aa=a[12:]
    for h,n in (([1,1],2),([-1,1],6),([-2,1],4),([-1,2],4)):
        for _ in range(n):
            aa,rem=qr(aa,h,p)
            assert not rem
    assert len(aa)==17
    return [v*pow(aa[-1],-1,p)%p for v in aa]

def det_subsets(E,rows):
    n=len(rows);state={0:E(1)}
    for row in rows:
        next_state={}
        for occupied,value in state.items():
            for j,w in enumerate(row):
                if occupied&(1<<j) or not w:continue
                q=value*w
                if (occupied>>(j+1)).bit_count()%2:q=-q
                s=occupied|(1<<j);next_state[s]=next_state.get(s,E(0))+q
        state=next_state
    return state.get((1<<n)-1,E(0))

def load_direct():
    from pathlib import Path
    from os import environ,pathsep
    from importlib.util import spec_from_file_location,module_from_spec
    key="dirk14-m6-one-two-live-bw-local-h2-affine-no-early-unit-through-fourth"
    tab=Path(__file__).resolve().with_name("PINNED.tsv")
    pins=dict(s.split("\t") for s in tab.read_text().splitlines()[1:])
    folders=environ.get("RK_M5_INPUT_ROOTS",str(tab.parent.parent)).split(pathsep)
    root=next(Path(f)/key for f in folders
              if (Path(f)/key/"SHA256SUMS").is_file() and
                 sha256((Path(f)/key/"SHA256SUMS").read_bytes()).hexdigest()==pins[key])
    spec=spec_from_file_location("WindowExactRing",root/"gate.py")
    mod=module_from_spec(spec);spec.loader.exec_module(mod)
    return mod

def original_fourth(E,r,A,cc,H):
    s=-r*(r+1)/H; D=(2*r-1)*(2-r)
    return s,D

def test_direct(R16,aps,bps,fixed_cc,p):
    G=load_direct()
    Fp=G.Ring(p,direct=True); E=G.Ring(p,Fp,[Fp(x) for x in R16],direct=True)
    r=E.e()
    ast=[G.ev(list(map(E,a)),r) for a in aps]
    bst=[G.ev(list(map(E,a)),r) for a in bps]
    assert len(ast)==len(bst)==5
    _=1/(ast[-1]*bst[-1])
    a,b=ast,bst
    while b:a,b=b,G.qr(a,b)[1]
    assert len(a)==2
    A=-a[0]/a[1]
    assert not G.ev(ast,A) and not G.ev(bst,A)
    H=r*r-4*r+1;s,D=original_fourth(E,r,A,fixed_cc,H)
    _=1/(r*(r-1)*(r+1)*H*D*(5*r*r-14*r+5)*A)
    x=[E(0),E(1)]
    ell=[E(1),-A]
    old=[r*(1+r)/(5*D),-6*(1-r)**2/(5*D)]
    k=-H/(10*D)
    xx=[E(1),r,s]
    p4=[E(0)]+G.hull(xx)
    P0=[E(0),E(0),r/2,-(1+r)/3,E(1)/4]
    f=[c*A**j for j,c in enumerate(fixed_cc)]
    rho=G.scale(f,G.ev(P0,E(1))/G.ev(f,E(1)))
    assert all(G.ev(rho,q)==G.ev(P0,q) for q in xx)
    _=1/G.ev(rho,xx[0])*1/G.ev(rho,xx[1])*1/G.ev(rho,xx[2])
    _=1/(G.ev(ell,xx[0])*G.ev(ell,xx[1])*G.ev(ell,xx[2]))
    b,e=G.qr(G.sub(rho,P0),p4[1:]);assert not e and len(b)<=2
    E4=G.add(G.add(G.mul(G.sub(old,[s]),G.mul(b,b)),
                   G.mul(G.mul(G.sub([E(0),1-k],old),x),b)),
             [E(0)]*3+[k])
    A0=G.prim(p4);A1=G.prim([E(0)]+p4)
    div=[G.ev(ell,z)/(z*G.ev(rho,z)) for z in xx]
    P=G.interp(xx,[w*G.ev(A1,z) for w,z in zip(div,xx)],True)
    Q=G.interp(xx,[w*G.ev(A0,z) for w,z in zip(div,xx)],True)
    L=G.sub(G.mul(ell,G.sub(A1,[E(0)]+A0)),
            G.mul([E(0)]+rho,G.sub(P,[E(0)]+Q)))
    B0,e=G.qr(L,p4);assert not e and len(B0)==5 and len(E4)==4
    _=1/(B0[-1]*E4[-1])
    rows=[[E(0)]*i+E4[::-1]+[E(0)]*(3-i) for i in range(4)]
    rows += [[E(0)]*i+B0[::-1]+[E(0)]*(2-i) for i in range(3)]
    ans=det_subsets(E,rows)
    assert ans*(1/ans)==E(1)
    return E.d

def test_fast(R16,aps,bps,cc,p):
    from flint import fmpz_mod_poly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx
    mu=fmpz_mod_poly_ctx(p); seen=0
    r0=nmod_poly(R16,p); prod0=nmod_poly([1],p)
    for fac,mult in r0.factor()[1]:
        prod0*=fac**mult
        E=fq_default_ctx(modulus=mu([int(y) for y in fac]),fq_type="FQ_NMOD",var="r")
        P=fq_default_poly_ctx(E);r=E.gen()
        x=P([0,1])
        aa,bb=[P([ev(a,r) for a in rr]) for rr in (aps,bps)]
        assert aa.degree()==bb.degree()==4
        g=aa.gcd(bb);assert g.degree()==1
        A=-g[0]/g[1]
        assert aa(A).is_zero() and bb(A).is_zero()
        H=r*r-4*r+1;s,D=original_fourth(E,r,A,cc,H)
        assert not (r*(r-1)*(r+1)*H*D*(5*r*r-14*r+5)*A).is_zero()
        xx=[E(1),r,s]
        p4=x*(x-1)*(x-r)*(x-s)
        ell=1-A*x
        phi=P([0,0,r/2,-(1+r)/3,E(1)/4])
        F=P([c*A**i for i,c in enumerate(cc)])
        assert not F(1).is_zero()
        rho=F*(phi(1)/F(1))
        assert all(rho(u)==phi(u) and not (rho(u)*ell(u)).is_zero() for u in xx)
        b,rm=divmod(rho-phi,p4//x)
        assert rm.is_zero() and b.degree()<=1
        old=P([r*(1+r)/(5*D),-6*(1-r)**2/(5*D)])
        k=-H/(10*D)
        E4=(old-s)*b*b+((1-k)*x-old)*x*b+k*x**3
        I=lambda a:P([0]+[a[j]/(j+1) for j in range(a.degree()+1)])
        def it(pol):
            ans=P([0])
            for i,u in enumerate(xx):
                q=P([1])
                for j,v in enumerate(xx):
                    if i!=j:q*=(x-v)/(u-v)
                ans+=q*ell(u)*pol(u)/(u*rho(u))
            return ans
        Ip4,Ixp4=I(p4),I(x*p4)
        Z,e=divmod(ell*(Ixp4-x*Ip4)-x*rho*(it(Ixp4)-x*it(Ip4)),p4)
        assert e.is_zero() and E4.degree()==3 and Z.degree()==4
        assert E4.gcd(Z).degree()==0
        seen+=fac.degree()*mult
    assert prod0==r0
    return seen

if __name__=="__main__":
    print("Exact degree-44 atlas removes r^12 (r+1)^2 (r-1)^6 (r-2)^4 (2r-1)^4.")
    for p in (2591,202751):
        assert 0!=429%p and all(p%k for k in range(2,isqrt(p)+1))
        roots=fixed_roots(p);dig=sha256();seen=0
        for t,alpha in permutations(roots,2):
            cc=f_coeffs(roots,t,alpha,p)
            rowP=[combine(v,cc,p) for v in P]
            rowQ=[combine(v,cc,p) for v in R]
            raw=(res_direct if direct else res_fast)(rowP,rowQ,44,p)
            atlas=remove(raw,p)
            for r in atlas:dig.update(int(r).to_bytes(4,"big"))
            seen+=(test_direct if direct else test_fast)(atlas,rowP,rowQ,cc,p)
        assert seen==480
        print(f"{p}: 30 ordered pairs, degree-16 atlas and 480 accumulated degrees, true fourth cubic and charged-zero quartic coprime; {dig.hexdigest()}.")
