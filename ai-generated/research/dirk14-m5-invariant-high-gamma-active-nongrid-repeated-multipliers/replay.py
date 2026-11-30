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
Z=Poly(0)
A1=pseudo([Z]+F,q)
B2=pseudo([Z,Z]+F,q)
V=12*sum(D0)

def one_pole_relative():
    dd=[b-d*a for a,b in zip(A1,B2)]
    assert dd[0]==24*(s-4)*(s-6)*(s-5)*(s*s-6*s+17)
    M=[E*r-d**3*V*a for r,a in zip(R,A1)]
    j=M[0]-d**2*V*dd[0]
    k=[dd[0]*M[i]-dd[i]*M[0] for i in (1,2)]
    L=8*d*j**3+4*q[2]*j**2*M[0]+2*q[1]*j*M[0]**2+q[0]*M[0]**3
    return (*k,L)

def double_pole_relative():
    J=[c-d*d*f for c,f in zip(B2,F)]
    K=[d*b-d*d*f for b,f in zip(A1,F)]
    delta=J[0]*K[1]-J[1]*K[0]
    assert delta==36*(s-2)*(s*s-5*s+10)*(s-7)**3*(s-6)**2*(s-5)**4
    M=[E*r-d**4*V*f for r,f in zip(R,F)]
    X=M[0]*K[1]-M[1]*K[0]
    Y=J[0]*M[1]-J[1]*M[0]
    return (M[2]*delta-X*J[2]-Y*K[2],
            4*X*d*d*delta*V-(2*X+Y)**2,
            -d*Y**3+q[2]*Y*Y*X-q[1]*Y*X*X+q[0]*X**3)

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

G=[tuple(deflate(A)[0] for A in xs) for xs in (one_pole_relative(),double_pole_relative())]
PAIRS=((0,1),(0,2))
INPUTS=[((10,6),(11,6),(34,18)),((6,6),(22,12),(34,18))]
RAW=[(90,276),(132,204)]
VALUES=[((6,12,7,8,6,4,11,6,6),(18,12,0,0,12,16,17,18,18)),
        ((12,0,0,0,2,22,10,12,12),(18,0,1,0,3,30,17,18,18))]
REDUCED=[(18,147),(50,81)]
PIVOTS=[[17,-6,1],[10,-5,1]]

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
def remove(A,pivot):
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
        q,r=div(A,pivot)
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
    assert [tuple((f.deg(0),f.deg(1)) for f in gs) for gs in G]==INPUTS
    if '--emit-raw' in argv:
        print(dumps([[flint_raw(gs[i],gs[j]) for i,j in PAIRS] for gs in G]))
        raise SystemExit()
    all_raw=loads(src.read_text())
    assert [tuple(len(f)-1 for f in rs) for rs in all_raw]==RAW
    for c,gs in enumerate(G):
        vs=[]
        for k,((i,j),f) in enumerate(zip(PAIRS,all_raw[c])):
            A,B=gs[i],gs[j]
            if '--flint-fast' not in argv:
                n=verify_interpolation(A,B,f)
                print(f"case {c}, Sylvester {i}{j}: {n} exact integer Bareiss evaluations.",flush=True)
            if fmpz_mpoly_ctx is not None:
                assert f==flint_raw(A,B)
            else:assert '--flint-fast' not in argv
            q,facs=remove(f,PIVOTS[c])
            assert facs==VALUES[c][k] and len(q)-1==REDUCED[c][k]
            print(f"case {c}, Sylvester {i}{j}: exact removed powers {facs}; degree {len(q)-1}.",flush=True)
            vs.append(q)
        for p in PRIMES:
            assert p>7 and all(p%i for i in range(2,isqrt(p)+1)) and all(f[-1]%p for f in vs)
            assert mod_gcd(*vs,p)==[1],(p,c)
            if nmod_poly is not None:
                f,g=map(lambda q:nmod_poly(q,p),vs)
                w=f.gcd(g);assert w.degree()==0 and not w.is_zero()
            print(p,"case",c,"leading residues",[f[-1]%p for f in vs],"unit gcd")
    print("Exact resultant source",sha256(src.read_bytes()).hexdigest())
