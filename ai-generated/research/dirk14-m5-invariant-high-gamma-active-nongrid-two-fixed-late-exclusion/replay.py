#!/usr/bin/env python3
"""Exact integer FLINT determinant, independently checked modular determinants."""
from hashlib import sha256
from math import isqrt
from sys import argv
from forms import D,PRIMES,forms
from sparse_int import P as Poly,var
try:
    from flint import fmpz_mpoly_ctx
except ImportError:
    raise SystemExit("The formal integer resultant derivation needs python-flint.")
s,t,a,_=map(var,range(4))

# Raw degree; exact powers at sigma=0,...,7 and (for absent) pivot quadratic;
# reduced degree. These are formal before putting a on the fixed D grid.
LEDGER={
 "absent":[(60,(5,10,5,6,2,3,4,5,5),10),(195,(15,15,0,0,0,9,14,15,15),97)],
 "endpoint":[(5,(0,0,0,0,0,0,0,0),5),(18,(0,0,0,0,0,0,0,0),18)],
 "first":[(36,(0,0,1,0,0,1,5,6),23),(36,(0,0,1,0,0,1,4,5),25)],
 "unfirst":[(45,(0,4,6,2,0,2,8,11),12),(78,(0,0,2,0,0,2,12,15),47),
            (78,(0,0,2,0,0,2,10,13),51)],
}
DEGREES={
 "absent":((8,5,5),(9,5,5),(30,15,15)),
 "endpoint":((5,0,5),(18,0,15)),
 "first":((3,3,3),(9,8,8),(9,7,7)),
 "unfirst":((3,3,3),(12,9,9),(20,16,16),(20,14,14)),
}

def hor(f,x,p=None):
    z=0
    for y in reversed(f):z=z*x+y if p is None else (z*x+y)%p
    return z

def intdet(M):
    n=len(M);old=sign=1
    for j in range(n-1):
        i=next((k for k in range(j,n) if M[k][j]),None)
        if i is None:return 0
        if i!=j:M[j],M[i]=M[i],M[j];sign=-sign
        piv=M[j][j]
        for i in range(j+1,n):
            w=M[i][j]
            for k in range(j+1,n):
                q,r=divmod(piv*M[i][k]-w*M[j][k],old)
                assert r==0
                M[i][k]=q
            M[i][j]=0
        old=piv
    return sign*M[-1][-1]

def moddet(M,p):
    n=len(M);out=1
    for j in range(n):
        i=next((k for k in range(j,n) if M[k][j]),None)
        if i is None:return 0
        if i!=j:M[j],M[i]=M[i],M[j];out=-out
        v=M[j][j];out=out*v%p
        vi=pow(v,-1,p); row=M[j]
        for i in range(j+1,n):
            c=M[i][j]*vi%p
            if c:
                rr=M[i]
                for k in range(j+1,n):rr[k]=(rr[k]-c*row[k])%p
    return out%p

def syl(f,g):
    # Lists contain every coefficient at the formal T degree, descending.
    m=len(f)-1;n=len(g)-1
    return [[0]*k+f+[0]*(n-1-k) for k in range(n)]+[[0]*k+g+[0]*(m-1-k) for k in range(m)]

def specialize(P,aa,p=None):
    # First replace a by a fixed scalar; leave the formal degree in t.
    sdegs=max(P.deg(0),0)
    tdegs=max(P.deg(1),0)
    ap=[aa**k if p is None else pow(aa,k,p) for k in range(max(P.deg(2),0)+1)]
    f=[[0]*(sdegs+1) for _ in range(tdegs+1)]
    for (i,j,k,l),v in P.d.items():
        assert l==0
        f[j][i]+=int(v)*ap[k]
    if p is not None:
        return [[x%p for x in r] for r in f]
    return f

def partial_checks(P,Q,R):
    # Exact Bareiss spot checks in characteristic zero, independent of FLINT.
    for aa,ss in ((-2,-1), (0,8), (1,9), (3,-3), (2,11), (-1,25)):
        x=[hor(f,ss) for f in specialize(P,aa)][::-1]
        y=[hor(g,ss) for g in specialize(Q,aa)][::-1]
        z=hor(specialize(R,aa)[0],ss)
        assert intdet(syl(x,y))==z,(aa,ss)

def modular_identity(P,Q,R,p,aa):
    # The entire modular determinant is checked by its degree bound.
    f=specialize(P,aa,p)[::-1]; g=specialize(Q,aa,p)[::-1]
    r=specialize(R,aa,p)[0]
    bound=P.deg(0)*Q.deg(1)+Q.deg(0)*P.deg(1)
    assert p>bound>=R.deg(0)
    for ss in range(bound+1):
        x=[hor(a,ss,p) for a in f];y=[hor(b,ss,p) for b in g]
        assert moddet(syl(x,y),p)==hor(r,ss,p),(p,aa,ss)
    return bound+1

def trim(f):
    while f and not f[-1]:f.pop()
    return f
def gcd(f,g,p):
    f=trim(f[:]);g=trim(g[:])
    while g:
        n=len(g)-1;iv=pow(g[-1],-1,p)
        for j in range(len(f)-len(g),-1,-1):
            c=f[j+n]*iv%p
            for k,q in enumerate(g):f[j+k]=(f[j+k]-c*q)%p
        f,g=g,trim(f[:n])
    assert f
    return [x*pow(f[-1],-1,p)%p for x in f]

def formal():
    C=fmpz_mpoly_ctx.get(('s','t','a','b'))
    b=C.gen(0)
    one=C.constant(1)
    mods=[b-j for j in range(8)]
    out={}
    args=forms()
    for name,v in args.items():
        assert tuple(tuple(x.deg(k) for k in range(3)) for x in v)==DEGREES[name]
        q=(*mods,b*b-9*b+26) if name=="absent" else mods
        raw=(C.from_dict(x.d) for x in v) if name=="endpoint" else (
            C.from_dict(v[0].d).resultant(C.from_dict(x.d),1) for x in v[1:])
        polys=[];test=[]
        for j,(r,want) in enumerate(zip(raw,LEDGER[name])):
            assert not r.is_zero() and r.degrees()[1]==0
            d0=r.degrees()[0];x=r
            ex=[]
            for f in q:
                n=0
                while (x%f).is_zero():
                    x=x//f;n+=1
                    assert not x.is_zero()
                ex.append(n)
            assert (d0,tuple(ex),x.degrees()[0])==want
            f=Poly({k:int(v) for k,v in x.to_dict().items()})
            if name!="endpoint":
                z=Poly({k:int(v) for k,v in r.to_dict().items()})
                partial_checks(v[0],v[1+j],z)
                test.append((v[0],v[1+j],z))
            polys.append(f)
            dig=sha256(repr(sorted(f.d.items())).encode()).hexdigest()
            print(name,j,(d0,tuple(ex),x.degrees()[0]),dig,flush=True)
        assert len(polys)==len(LEDGER[name])
        out[name]=(polys,test)
    return out

def run(data,p):
    assert p>7 and 429%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[j for j in range(p) if hor(D,j,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    checks=0;lead={}
    for name,(polys,test) in data.items():
        z=[1]*len(polys)
        for aa in roots:
            fs=[specialize(f,aa,p)[0] for f in polys]
            assert all(f[-1] for f in fs)
            for j,f in enumerate(fs):z[j]=z[j]*f[-1]%p
            g=fs[0]
            for f in fs[1:]:g=gcd(g,f,p)
            assert g==[1],(p,aa,name,g)
            if '--fast' not in argv:
                for f,h,r in test:checks+=modular_identity(f,h,r,p,aa)
        lead[name]=z
    print(p,"all six split roots, unit reduced gcds and nonzero leading products",lead,
          "independent degree-complete modular determinant evaluations",checks,flush=True)
if __name__=='__main__':
    data=formal()
    for p in PRIMES:run(data,p)
