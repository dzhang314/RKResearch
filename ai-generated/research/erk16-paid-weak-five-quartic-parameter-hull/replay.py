#!/usr/bin/env python3
"""Universal local projective obstruction over the degree-seven candidate hull."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import sys

from flint import fmpz_mat, fmpz_poly

sys.set_int_max_str_digits(0)
D=Path(__file__).resolve().parent.parent
scope={}
original=D/"erk16-weak-five-quartic-split-projective"/"replay_filter.py"
assert sha256(original.read_bytes()).hexdigest()=="356682982c3c06dab45145285571d4969aa3623d4cdb9865645e9e68522275a4"
source=original.read_text()
pre=source.split('mats, paid103 = build()')[0]
assert pre.count("    normalized = []")==pre.count("        assert content > 0")==1
pre=pre.replace("    normalized = []","    normalized = []; arithmetic_scales=[]")
pre=pre.replace("        assert content > 0",
                "        assert content > 0\n        arithmetic_scales.append((scale,content))")
pre=pre.replace("    return mats,paid103","    return normalized,arithmetic_scales")
exec(pre,scope)
cofactor,scales=scope["build"]()
def strip(x):
    assert x>0
    for p in (2,3,5,7,11,13):
        while x%p==0:x//=p
    return x
assert len(cofactor)==len(scales)==20
assert all(strip(a)==strip(b)==1 for a,b in scales)
T=[-625,3250,-6300,4840,-160,-1440,432]
base=fmpz_poly([-5,8])*fmpz_poly(T)
n=7
l=int(base[n])
assert l==3456
star=[int(base[i])*l**(n-1-i) for i in range(n)]+[1]
assert star[-1]==1
MAXDEG=42
red=[]
x=fmpz_poly([0,1]); modulus=fmpz_poly(star)
for i in range(MAXDEG+1):
    v=(x**i)%modulus
    red.append(tuple(int(v[j]) for j in range(n)))
redx=[[(j,c) for j,c in enumerate(a) if c] for a in red]
red2={}
for i in range(MAXDEG+1):
    for j in range(MAXDEG+1):
        red2[i,j]=[(a*n+b,v*w) for a,v in redx[i] for b,w in redx[j]]

class R:
    def __init__(self,v=0):
        self.v=tuple(v) if isinstance(v,(list,tuple)) else (int(v),)+(0,)*(n*n-1)
    def __add__(self,a):
        if not isinstance(a,R):a=R(a)
        return R([x+y for x,y in zip(self.v,a.v)])
    __radd__=__add__
    def __eq__(self,a):
        if not isinstance(a,R):a=R(a)
        return self.v==a.v
    def __neg__(self):
        return R([-x for x in self.v])
    def __sub__(self,a):
        return self+-a
    def __rsub__(self,a):
        return a+-self
    def __mul__(self,a):
        if not isinstance(a,R):
            a=int(a)
            return R([x*a for x in self.v])
        # Padding 2*n-1 makes every bidegree term exact and distinct.
        def packed(r):
            z=[0]*n*(2*n-1)
            for i in range(n):
                z[i*(2*n-1):i*(2*n-1)+n]=r.v[i*n:(i+1)*n]
            return fmpz_poly(z)
        z=packed(self)*packed(a)
        out=[0]*(n*n)
        for d,co in enumerate(z.coeffs()):
            if co:
                i,j=divmod(d,2*n-1)
                for s,w in red2[i,j]:
                    out[s]+=int(co)*w
        return R(out)
    __rmul__=__mul__
    def value(self,u,v,p):
        up=[pow(u,i,p) for i in range(n)]
        vp=[pow(v,i,p) for i in range(n)]
        return sum(a*up[i]*vp[j] for i in range(n) for j,a in enumerate(self.v[i*n:(i+1)*n]))%p
    def mulmon(self,i,j):
        out=[0]*(n*n)
        for a in range(n):
            for b in range(n):
                c=self.v[a*n+b]
                if c:
                    for s,w in red2[i+a,j+b]:
                        out[s]+=c*w
        return out

def lifted(f,degree=None):
    if degree is None:degree=max(i+j for i,j in f if f[i,j])
    a=[0]*(n*n)
    for (i,j),c in f.items():
        if c:
            for s,w in red2[i,j]:
                a[s]+=int(c)*l**(degree-i-j)*w
    return R(a)

def det(M):
    N=len(M)
    @lru_cache(None)
    def inner(mask):
        if mask==0:return 1
        i=N-mask.bit_count()
        js=[j for j in range(N) if mask>>j&1]
        return sum((-1)**q*M[i][j]*inner(mask^(1<<j)) for q,j in enumerate(js))
    return inner((1<<N)-1)

# The cleared local equations use a single unit (420*l^4).
M=[[lifted({(i,0):420//(i+j+2)},4) for i in range(5)] for j in (0,1)]
M += [[lifted({(0,k):(-1)**k*comb(i,k)*(420//(k+j+2)) for k in range(i+1)},4)
       for i in range(5)] for j in (0,1)]
assert all(420%a==0 for a in range(2,8))

# Clear the common denominator and l^2 from the original Hankel moment map.
beta= lcm(*((j+2)*(j+3) for j in range(14)))
U=lifted({(1,0):1},1); V=lifted({(0,1):1},1)
Z=l-V
B=[[((beta//((i+j+4)*(i+j+5)))*l*l)
    -(beta//((i+j+3)*(i+j+4)))*l*(U+Z)
    +(beta//((i+j+2)*(i+j+3)))*(U*Z)
    for i in range(5)] for j in range(8)]
assert beta%((13+2)*(13+3))==0
rows3=list(combinations(range(6),3))

def scalar_gates(q):
    seq=[sum(a*b for a,b in zip(r,q)) for r in B]
    return [det([[seq[i+j] for j in range(3)] for i in rr]) for rr in rows3]

def witness_basis(M,ri,ci):
    sub=[[M[r][c] for c in ci] for r in ri]
    delta=det(sub)
    free=[c for c in range(5) if c not in ci]
    W=[]
    for c in free:
        sol=[0]*5; sol[c]=delta
        for j,b in enumerate(ci):
            q=[[(-M[rr][c] if t==j else sub[i][t]) for t in range(3)]
               for i,rr in enumerate(ri)]
            sol[b]=det(q)
        W.append(sol)
    return delta,W

def as_cubics(spots):
    for aa,dd,t,u in zip(*spots):
        # Coefficients in B/A, multiplied by 2. The four entries are
        # evaluations at projective vectors (1,0),(0,1),(1,1),(1,-1).
        yield [2*aa,t-u-2*dd,t+u-2*aa,2*dd]

def binary_res(a,b):
    rows=[]
    for c in (a,b):
        for i in range(3):
            rows.append([0]*i+list(reversed(c))+[0]*(2-i))
    return det(rows)
@lru_cache(None)
def make_gates(ri,ci):
    delta,(a,b)=witness_basis(M,ri,ci)
    for rr in ri:
        assert sum(x*y for x,y in zip(M[rr],a))==0
        assert sum(x*y for x,y in zip(M[rr],b))==0
    c=[x+y for x,y in zip(a,b)]
    d=[x-y for x,y in zip(a,b)]
    coeffs=list(as_cubics([scalar_gates(q) for q in (a,b,c,d)]))
    sample=scalar_gates([2*x+3*y for x,y in zip(a,b)])
    assert all(sum(c*2**(3-j)*3**j for j,c in enumerate(poly))==2*val
               for val,poly in zip(sample,coeffs))
    return delta,coeffs

# A constant in the ideal is a universal obstruction on the hull.  Put
# the constant coordinate last so a last-support row reads it directly.
def multiples(g):
    rows=[]
    for i in range(n):
        for j in range(n):
            row=g.mulmon(i,j)
            rows.append(row[1:]+row[:1])
    return rows

def hnf_rows(rows):
    hnf=fmpz_mat(rows).hnf()
    assert hnf.is_hnf()
    # Row HNF is an exact integer operation preserving the row lattice.
    return [[int(hnf[i,j]) for j in range(n*n)] for i in range(hnf.nrows())
            if any(hnf[i,j] for j in range(n*n))]


def constant(rows):
    return abs(next(row[-1] for row in rows if row[-1] and not any(row[:-1])))

L=hnf_rows(sum((multiples(lifted(c)) for c in cofactor),[]))
print("integer multiplication lattice after 20 cofactor minors: row rank",len(L),flush=True)
for ri,ci,pairs in [
    ((0,1,2),(0,1,2),[(0,1),(0,2),(0,3),(1,4),(2,5),(1,-1)]),
    ((0,1,3),(0,1,2),[(0,1)]),
]:
    delta,A=make_gates(ri,ci)
    for i,j in pairs:
        Btest=A[j] if j>=0 else [sum((k+1)**2*q[t] for k,q in enumerate(A)) for t in range(4)]
        L=hnf_rows(L+multiples(delta*binary_res(A[i],Btest)))
        raw=constant(L)
        print("pivot",ri,ci,"cubic selectors",i,j,"constant bits",raw.bit_length(),
              "unpaid part",strip(raw),flush=True)
assert strip(raw)==1
pays=[]
for p in (2,3,5,7,11,13):
    e=0
    while raw%p==0:
        raw//=p
        e+=1
    pays.append((p,e))
assert raw==1
print("unit constant exact factorization",pays)
print("OK: no projective weak-five fibre on the degree-seven parameter hull in any 16!-paid field")
