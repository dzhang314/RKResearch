#!/usr/bin/env python3
"""Integer interpolation certificate for the real simple non-G terminal pole."""
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from sys import argv
from math import isqrt
from sparse_int import P as Poly,var
try:
    from flint import fmpz_mpoly_ctx,nmod_poly
except ImportError:
    fmpz_mpoly_ctx=nmod_poly=None

D=[1,-27,225,-825,1485,-1287,429]
PRIMES=[1237,1361,202751,202987]
s,t,_,_=map(var,range(4))
d=(s-7)*(s-6)*(s-5)
q=[Poly(24),36*(s-5),12*(s-6)*(s-5),d]
F=[Poly(6),6*(s-4),(s-4)*(s-5)]
E=-s*(s-7)*(s-2)*(s-1)
D0=[k*t**j for j,k in enumerate(D)]
def pseudo(f,g):
    f=f[:]
    for j in range(len(f)-len(g),-1,-1):
        z=f[j+len(g)-1]
        f=[v*g[-1] for v in f]
        for i,u in enumerate(g):f[j+i]-=z*u
    assert not any(f[len(g)-1:])
    return f[:len(g)-1]
R=pseudo(D0,q)
B=pseudo([Poly(0)]+F,q)
Dd=[v-d*f for f,v in zip(F,B)]
assert Dd[0]==-6*(s-5)*(s*s-9*s+26)
V=12*sum(D0)
M=[E*r-d**4*V*f for r,f in zip(R,F)]
K=[Dd[0]*M[j]-Dd[j]*M[0] for j in (1,2)]
J=M[0]-d**3*V*Dd[0]
L=8*d*J**3+4*q[2]*J**2*M[0]+2*q[1]*J*M[0]**2+q[0]*M[0]**3

def deflate(A):
    vals=[]
    for j in range(8):
        k=0
        while True:
            q,r=A.linear_div(0,j)
            if r:break
            A=q;k+=1
            assert A
        vals.append(k)
    k=min(u[1] for u in A.d)
    return A.monomial_div(1,k),vals,k

G=[deflate(A) for A in (*K,L)]
PAIRS=((0,1),(0,2))
EXPECTED_INPUTS=( (10,6), (12,6), (36,18) )
EXPECTED_RAW=(102,306)
EXPECTED_VAL=((6,12,6,7,2,6,12,12,6),(18,18,0,0,0,18,24,36,18))
EXPECTED_REDUCED=(27,156)

def coefficients(poly):
    assert poly.deg(1)==poly.deg(2)==poly.deg(3)==0
    return [poly.d.get((j,0,0,0),0) for j in range(poly.deg(0)+1)]
def horner(f,z):
    a=0
    for v in reversed(f):a=a*z+v
    return a
def bareiss(M):
    n=len(M); prev=sign=1
    for j in range(n-1):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if j!=i:M[j],M[i]=M[i],M[j];sign=-sign
        pivot=M[j][j]
        for k in range(j+1,n):
            row=M[k]; f=row[j]
            for l in range(j+1,n):
                z=pivot*row[l]-f*M[j][l]
                q,r=divmod(z,prev);assert r==0
                row[l]=q
            row[j]=0
        prev=pivot
    return sign*M[-1][-1]
def sylvester_int(a,b):
    m=len(a)-1;n=len(b)-1
    M=[[0]*k+a+[0]*(n-1-k) for k in range(n)]+[[0]*k+b+[0]*(m-1-k) for k in range(m)]
    return bareiss(M)
def verify_interpolation(A,B,expected):
    f=[coefficients(x) if x else [] for x in A.coeffs(1)][::-1]
    g=[coefficients(x) if x else [] for x in B.coeffs(1)][::-1]
    bound=A.deg(0)*B.deg(1)+B.deg(0)*A.deg(1)
    assert len(expected)-1<=bound
    # Degree bound holds for the fixed formal Sylvester matrix, including
    # symbolic leading-coefficient drop at individual integer evaluations.
    for sigma in range(-bound//2, -bound//2+bound+1):
        a=[horner(c,sigma) for c in f];b=[horner(c,sigma) for c in g]
        assert horner(expected,sigma)==sylvester_int(a,b),(sigma,bound)
    return bound+1

def flint_raw(A,B):
    C=fmpz_mpoly_ctx.get(('s','t','a','b'))
    r=C.from_dict(A.d).resultant(C.from_dict(B.d),1)
    return list(map(int,coefficients(Poly(r.to_dict()))))

def trim(f):
    while f and not f[-1]:f.pop()
    return f
def div(f,g,p=None):
    f=f[:];q=[0]*max(0,len(f)-len(g)+1)
    for k in range(len(q)-1,-1,-1):
        if p is not None:c=f[k+len(g)-1]*pow(g[-1],-1,p)%p
        else:c,r=divmod(f[k+len(g)-1],g[-1]);assert not r
        q[k]=c
        for j,v in enumerate(g):
            z=f[k+j]-c*v
            f[k+j]=z%p if p is not None else z
    assert not any(f[len(g)-1:])
    return trim(q),trim(f[:len(g)-1])
def remove(A):
    vals=[]
    for g in ([ -j,1] for j in range(8)):
        k=0
        while True:
            q,r=div(A,g)
            if r:break
            assert q
            A=q;k+=1
        vals.append(k)
    b=0
    while True:
        q,r=div(A,[26,-9,1])
        if r:break
        assert q
        A=q;b+=1
    return A,tuple(vals+[b])
def mod_gcd(f,g,p):
    f=trim([x%p for x in f]);g=trim([x%p for x in g])
    while g:
        _,r=div(f,g,p)
        f,g=g,r
    assert f
    v=pow(f[-1],-1,p)
    return [x*v%p for x in f]

if __name__=='__main__':
    src=Path(__file__).with_name('raw-resultants.json')
    gs=[a for a,_,_ in G]
    assert tuple((f.deg(0),f.deg(1)) for f in gs)==EXPECTED_INPUTS
    if '--emit-raw' in argv:
        print(dumps([flint_raw(gs[i],gs[j]) for i,j in PAIRS]))
        raise SystemExit()
    rs=loads(src.read_text())
    assert tuple(len(f)-1 for f in rs)==EXPECTED_RAW
    vs=[]
    for k,((i,j),f) in enumerate(zip(PAIRS,rs)):
        A,B=gs[i],gs[j]
        if '--flint-fast' not in argv:
            n=verify_interpolation(A,B,f)
            print(f"Sylvester {i}{j}: {n} exact integer Bareiss evaluation identities.",flush=True)
        if fmpz_mpoly_ctx is not None:
            assert f==flint_raw(A,B)
        else:assert '--flint-fast' not in argv
        q,facs=remove(f)
        assert facs==EXPECTED_VAL[k] and len(q)-1==EXPECTED_REDUCED[k]
        print(f"Sylvester {i}{j}: exact removed exponents {facs}; reduced degree {len(q)-1}.",flush=True)
        vs.append(q)
    for p in PRIMES:
        assert p>7 and all(p%i for i in range(2,isqrt(p)+1)) and all(f[-1]%p for f in vs)
        assert mod_gcd(*vs,p)==[1],p
        if nmod_poly is not None:
            f,g=map(lambda q:nmod_poly(q,p),vs)
            w=f.gcd(g);assert w.degree()==0 and not w.is_zero()
        print(p,"leading residues",[f[-1]%p for f in vs],"unit gcd")
    print("Exact resultant source",sha256(src.read_bytes()).hexdigest())
