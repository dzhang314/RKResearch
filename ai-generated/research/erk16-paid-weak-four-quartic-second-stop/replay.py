#!/usr/bin/env python3
"""Use the actual second-new-clock port on an exact common norm candidate."""
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from runpy import run_path
import sys

from flint import fmpz_mod_poly_ctx, fmpz_poly

sys.set_int_max_str_digits(0)
folder=Path(__file__).resolve().parent
base=run_path(str(folder.parent/"erk16-paid-weak-five-cubic-reflected-exit"/"norms.py"))
packet=base["CASES"][0]
n=7
k=4
J,S=packet[3:5]
mods=[
    61691621,
    170818380611,
    154725142165763822653461576656289198159170597465165421272572056578341294627488461339343821638974847686255872034736237933254433934690579462200909258260453569957253957619485754481761439114271246898696252313949137550112370932623817568101015884256767527005749194895474020187443257276068364648087979348931194281035090417544987401183570293948369921456447055616460335613123883280564607565123366627047701379363263123437875876062977733880224896032857644579837679737646006184142193887964730299372227523725373512510937160294344169639342922129441576008046312455405202501138842551369264303396775132197819921617082059965784519368953972997954763846178825997033745780392300486713569274169535339899083883
]
baseP=base["norm_polynomials"](packet,[(1,0),(0,1),(1,1),(1,-1)])
P=[]
for f in baseP:
    g=gcd(*f)
    unit=g//base["strip"](g)
    P.append([a//unit for a in f])
G=0
for i,j in ((0,1),(0,2)):
    r=abs(int(fmpz_poly(P[i]).resultant(fmpz_poly(P[j]))))
    assert r
    G=gcd(G,base["strip"](r))
    print("integer resultant",i,j,"digits",len(str(r)),"unpaid gcd digits",len(str(G)),
          "SHA256",sha256(str(r).encode("ascii")).hexdigest(),flush=True)
assert G==mods[0]*mods[1]*mods[2]
assert gcd(G,2*3*5*7*11*13)==1

class Split(Exception): pass
class GuardZero(Exception): pass

def unit(c,m):
    d=gcd(c,m)
    if d not in (1,m):
        raise Split(d)
    assert d==1
    return pow(c,-1,m)
def guard(c,m):
    if c%m==0:
        raise GuardZero
    return unit(c,m)
def poly_gcd(C,m,aa):
    a=C([0])
    for b in aa:
        while not b.is_zero():
            lead=unit(int(b.leading_coefficient()),m)
            a,b=b,a%(b*lead)
        if not a.is_zero():
            a=a*unit(int(a.leading_coefficient()),m)
        if a.is_one():
            break
    return a

def rref(A,m):
    A=[row[:] for row in A]
    d=len(A[0])
    piv=[]
    for j in range(d):
        i=len(piv)
        h=next((k for k in range(i,len(A)) if gcd(A[k][j],m)==1),None)
        if h is None:
            h=next((k for k in range(i,len(A)) if A[k][j]!=0),None)
            if h is None:
                continue
        v=unit(A[h][j],m)
        A[i],A[h]=A[h],A[i]
        A[i]=[v*x%m for x in A[i]]
        for h,row in enumerate(A):
            c=row[j]
            if h!=i and c:
                A[h]=[(a-c*b)%m for a,b in zip(row,A[i])]
        piv.append(j)
    return A,piv

basis=list(combinations(range(n),k)); size=len(basis)
lookup={B:i for i,B in enumerate(basis)}
def elementary(comp,m):
    matrix=[[[0]*size for _ in basis] for _ in range(k+1)]
    for c,B in enumerate(basis):
        for mask in range(1<<k):
            I=[i for i in range(k) if mask>>i&1]
            last = n-1 in B and B.index(n-1) in I
            use=range(n) if last else (None,)
            for t in use:
                r0=tuple((t if q==n-1 else q+1) if j in I else q for j,q in enumerate(B))
                if len(set(r0))<k:
                    continue
                sign=(-1)**sum(r0[i]>r0[j] for i in range(k) for j in range(i+1,k))
                r=lookup[tuple(sorted(r0))]
                matrix[len(I)][r][c]=(matrix[len(I)][r][c]+sign*(comp[t] if last else 1))%m
    return matrix

def second_gate(m):
    C=fmpz_mod_poly_ctx(m)
    candidate=poly_gcd(C,m,[C(q) for q in P])
    if candidate.is_one():
        print("modulus",len(str(m)),"digits: first gate alone excludes",flush=True)
        return []
    assert candidate.degree()==1
    a=-int(candidate[0])%m
    digest=lambda xs: sha256(','.join(map(str,xs)).encode("ascii")).hexdigest()
    print("modulus",len(str(m)),"digits; original first-stop polynomial monic linear; a digest",digest([a]),flush=True)
    guard(a,m)
    ja,sa=[base["ev"](q,a,m) for q in (J,S)]
    guard(ja,m)
    f=[(ja*s-sa*j)%m for j,s in zip((*J,0),S)]
    t=[0]*(n+1)
    t[n]=f[n+1]
    for i in range(n-1,-1,-1):
        t[i]=(f[i+1]+a*t[i+1])%m
    assert (f[0]+a*t[0])%m==0
    v=[t[i]*pow(a,i,m)%m for i in range(n+1)]
    di=unit(v[n],m)
    v=[w*di%m for w in v]
    E=elementary([(-x)%m for x in v[:-1]],m)
    assert E[0]==[[int(i==j) for j in range(size)] for i in range(size)]
    A=[[(sum((-1)**d*(420//(k+2+j-d))*E[d][r][c]
              for d in range(k+1)))%m for c in range(size)] for j in range(2) for r in range(size)]
    rows,piv=rref(A,m)
    print("simultaneous physical first-port kernel dimension",size-len(piv),flush=True)
    if len(piv)==size:
        return []
    if len(piv)!=size-1:
        return [(m, "nonunique weak-four factor")]
    free=next(i for i in range(size) if i not in piv)
    kernel=[0]*size
    kernel[free]=1
    for j,p in enumerate(piv):
        kernel[p]=-rows[j][free]%m
    assert all(sum(u*v for u,v in zip(row,kernel))%m==0 for row in A)
    mvec=lambda M: [sum(u*v for u,v in zip(row,kernel))%m for row in M]
    coeff=[0]*(k+1)
    for d,M in enumerate(E):
        image=mvec(M)
        lam=image[free]
        assert image==[u*lam%m for u in kernel]
        coeff[k-d]=(-1)**d*lam%m
    assert coeff[k]==1
    Q=C(coeff)
    T=C(v)
    other,r=divmod(T,Q)
    assert r.is_zero() and other.degree()==3
    stop=[0]*(k+4)
    for i,c in enumerate(coeff):
        stop[i+3]=(stop[i+3]+c*unit(i+3,m))%m
        stop[i+2]=(stop[i+2]-c*unit(i+2,m))%m
    h=poly_gcd(C,m,[other,C(stop)])
    print("second distinct physical stop masked polynomial gcd degree",h.degree(),
          "Q / remaining gcd SHA256",digest(coeff),digest(map(int,h.coeffs())),flush=True)
    return [] if h.is_one() else [(m, "remaining second stop", h)]

def descend(m):
    try:
        return second_gate(m)
    except GuardZero:
        print("modulus",len(str(m)),"digits: forbidden paid first-stop guard",flush=True)
        return []
    except Split as x:
        c=x.args[0]
        return descend(c)+descend(m//c)
remain=sum((descend(m) for m in mods),[])
assert remain==[]
print("OK: no weak-four quartic with the actual second distinct stop in a 16!-paid field")
