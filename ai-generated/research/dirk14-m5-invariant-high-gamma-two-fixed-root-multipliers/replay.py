#!/usr/bin/env python3
"""Independent exact arithmetic for S with only the origin and one fixed proper root."""
from sparse_int import P as Poly,var,sylvester
from itertools import combinations
from math import isqrt
from pathlib import Path
from hashlib import sha256
from sys import argv
try:
    from flint import fmpz_mpoly_ctx,nmod_poly
except ImportError:
    fmpz_mpoly_ctx=nmod_poly=None
D=[1,-27,225,-825,1485,-1287,429]
PRIMES=(1237,1361,202751,202987)
s,t,a,_=map(var,range(4)) # s is sigma; in the repeat formulas this variable is u.
Z=Poly(0); U=Poly(1)
J=list(map(Poly,D))
def div_linear(f,r):
    n=[f[-1]]
    for c in reversed(f[1:-1]):n.append(c+r*n[-1])
    return n[::-1]
g=div_linear(J,a)
d=(s-7)*(s-6)*(s-5)
E=-s*(s-7)*(s-2)*(s-1)
q=[24*t**3,36*(s-5)*t*t,12*(s-6)*(s-5)*t,d]
F=[6*t*t,6*(s-4)*t,(s-4)*(s-5)]
Ss=((U,),(Z,U),(-a,U))
def ev(f,x):
    v=x*0
    for c in reversed(f):v=v*x+c
    return v
def conv(f,g):
    v=[Z]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):v[i+j]+=x*y
    return v
def rembar(f,q):
    f=f[:]
    n=max(0,len(f)-len(q)+1);d0=q[-1]
    for j in range(n-1,-1,-1):
        c=f[j+len(q)-1]
        f=[v*d0 for v in f]
        for i,b in enumerate(q):f[j+i]-=c*b
    assert not any(f[len(q)-1:])
    return f[:len(q)-1],n
def remove0(f,var):
    n=min(k[var] for k in f.d)
    return f.monomial_div(var,n),n
def reduce(f):
    assert f
    ex=[]
    for x in range(8):
        n=0
        while True:
            q,r=f.linear_div(0,x)
            if r:break
            assert q
            f=q;n+=1
        ex.append(n)
    return f,tuple(ex)
def prep(f):
    return reduce(remove0(f,1)[0])[0]

def covariants(P,W,Q,e,S):
    vr,n=rembar(P,Q)
    vf,m=rembar(W,Q)
    rb=[prep(e*ev(S,t)*r*d**m-12*ev(P,t)*w*d**n) for r,w in zip(vr,vf)]
    return vr,vf,rb

def full(h,res):
    S=Ss[h]; ww=conv(list(S),F)
    rv,wv,j=covariants(g,ww,q,t*t*E,S)
    qa=ev(q,a)
    L=[q[1]+a*q[2]+a*a*d,q[2]+a*d,d]
    _,_,ij=covariants(g,ww,L,t*t*E,S)
    normal=[res(j[i],j[k]) for i,k in combinations(range(3),2)]
    inside=[res(qa,k) for k in ij]
    endpoint=[(rv[i]*wv[k]-rv[k]*wv[i]).subvar(1,2) for i,k in combinations(range(3),2)]
    # The factor X-a cancels in the last overlapping multiplicity on every
    # regular scalar contact. Do not count t=a as an active-fifth fibre.
    O,S0,F0=(g,Ss[0],[Z]+F) if h==2 else (J,S,[Z]+ww)
    _,_,p=covariants(O,F0,q,t**3*E,S0)
    qb=ev(q,2*a)
    p0=prep(t**3*E*ev(S0,t)*ev(O,2*a)-12*ev(O,t)*ev(F0,2*a))
    overlap=[res(qb,c) for c in (p0,*p)]
    return {'regular':normal,'inside':inside,'endpoint':endpoint,'overlap':overlap}

def early(h):
    gg=[p*a**j for j,p in enumerate(g)]
    # Qbar = 70*(A3+u B2), hence Vbar and Cbar are scaled cardinals.
    Qbar=[-5+14*s,45-70*s,-105+70*s,Poly(70)]
    V=conv(Qbar,[Poly(-1),U])
    C=[sum(V[k]*(60//(k-j+1)) for k in range(j+1,5)) for j in range(4)]
    rv,_=rembar(conv(gg,C),Qbar)
    fit=(rv[2],rv[1],rv[1]+rv[2])[h]
    repeat=[rv[0],fit]
    # Q3 from weight z and the actual affine primitive with its zero at 0.
    Q3=list(map(Poly,[-4,30,-60,35]))
    F3=list(map(Poly,[-3,12,-10]))
    sc=([U],[Z,U],[Poly(-1),U])[h]
    rr,_=rembar(gg,Q3);rw,_=rembar(conv(sc,F3),Q3)
    dormant=[rr[i]*rw[j]-rr[j]*rw[i] for i,j in combinations(range(3),2)]
    return repeat,dormant

def derive():
    ck=fmpz_mpoly_ctx.get(('s','t','a','b')) if fmpz_mpoly_ctx is not None else None
    def res(J,K):
        if '--flint-fast' in argv:
            assert ck is not None
            return Poly(ck.from_dict(J.d).resultant(ck.from_dict(K.d),1).to_dict())
        v=sylvester(J,K)
        if ck is not None:
            q0=ck.from_dict(J.d).resultant(ck.from_dict(K.d),1)
            assert q0.to_dict()==v.d
        return v
    out=[]
    for h in range(3):
        hh={}
        for name,rs in full(h,res).items():
            rr=[]
            table=[]
            for x in rs:
                q,ex=reduce(x)
                rr.append(q)
                table.append((x.deg(0),ex,q.deg(0)))
            hh[name]=rr
            print(h,name,table,flush=True)
        rp,dm=early(h)
        print(h,"repeat degrees", [x.deg(0) for x in rp],flush=True)
        assert [q.deg(0) for q in rp]==[1,1]
        expected=[
            [[31,34,34],[22,25],[6,7,6],[15,26,29,30]],
            [[27,32,31],[22,24],[5,5,5],[15,27,27,30]],
            [[34,39,39],[23,25],[6,7,7],[12,21,24,24]],
        ]
        assert [[q.deg(0) for q in vv] for vv in hh.values()]==expected[h]
        out.append((hh,rp,dm))
    digits=tuple(sha256(repr(sorted(f.d.items())).encode()).hexdigest()
        for r,_,_ in out for vv in r.values() for f in vv)
    print("full coefficient digests", *digits)
    return out

def trim(f):
    while f and not f[-1]:f.pop()
    return f
def gcd(f,g,p):
    while g:
        f=f[:]
        i=pow(g[-1],-1,p)
        for j in range(len(f)-len(g),-1,-1):
            c=f[j+len(g)-1]*i%p
            for k,b in enumerate(g):f[j+k]=(f[j+k]-c*b)%p
        f,g=g,trim(f[:len(g)-1])
    assert f
    return [x*pow(f[-1],-1,p)%p for x in f]
def gcd_all(f,p):
    val=f[0]
    for g in f[1:]:val=gcd(val,g,p)
    if nmod_poly is not None:
        u=nmod_poly(f[0],p)
        for h in f[1:]:u=u.gcd(nmod_poly(h,p))
        assert u.degree()==0 and not u.is_zero()
    assert val==[1]
def s_at(h,x,a,p):
    return (1,x%p,(x-a)%p)[h]
def finite(p,out):
    assert p>7 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if ev(D,x)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    for k,(full,rp,dm) in enumerate(out):
        for a in roots:
            for n,v in full.items():
                r=[f.specialize(a,0,p) for f in v]
                assert all(f[-1] for f in r),(p,k,a,n)
                gcd_all(r,p)
            r=[f.specialize(a,0,p) for f in rp]
            assert all(f[-1] for f in r)
            gcd_all(r,p)
            assert any(f.specialize(a,0,p)[0] for f in dm)
            x,y=2*a%p,7*pow(15,-1,p)*a%p
            assert ev(D,x)%p and ev(D,y)%p
            ga=div_linear(D,a)
            assert (D[0]+a*ga[0])%p==0
            assert s_at(k,x,a,p) and s_at(k,y,a,p)
            val=87808*ev(ga,x)*s_at(k,y,a,p)+540000*ev(ga,y)*s_at(k,x,a,p)
            assert val%p
    assert 35*2**3-60*2**2+30*2-4==96
    print(p,"18 (fixed root,multiplicity) pairs pass repeat/dormant/early ratio and four active fifth filters",flush=True)
def short_data(p):
    roots=[x for x in range(p) if ev(D,x)%p==0]
    assert len(roots)==6
    data=[]
    for k in range(3):
        rp,dm=early(k)
        for a in roots:
            r,f=[g.specialize(a,0,p) for g in rp]
            assert len(r)==len(f)==2 and r[1] and f[1]
            pivot=(r[0]*f[1]-r[1]*f[0])%p
            x,y=2*a%p,7*pow(15,-1,p)*a%p
            ga=div_linear(D,a)
            ratio=(87808*ev(ga,x)*s_at(k,y,a,p)+540000*ev(ga,y)*s_at(k,x,a,p))%p
            data.append([pivot,*[f.specialize(a,0,p)[0] for f in dm],
                         ev(D,x)%p,ev(D,y)%p,ratio])
    return data
def line():
    return 'def short1237 : List (List Int) := '+repr(short_data(1237))
if __name__=='__main__':
    if '--emit-lean' in argv:
        print(line())
    else:
        assert line() in Path(__file__).with_name('M5InvariantTwoFixedRoots.lean').read_text().splitlines()
        out=derive()
        for p in PRIMES:finite(p,out)
        print("Exact symbolic and finite arithmetic verified"+(" with independent FLINT." if nmod_poly is not None else "."))
