from fractions import Fraction as R
from math import comb,prod
from pathlib import Path
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    from flint import fmpq as FQ,fmpq_poly as FP,fmpq_mat as FM,nmod_poly as NP
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])
def scaled(a,k):
    return trim([k*x for x in a])
def mul(a,b):
    if not a or not b: return []
    c=[R(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return trim(c)
def diff(a,b):
    return add(a,scaled(b,-1))
def divrem(a,b):
    a=list(a); q=[R(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        d=len(a)-len(b)
        k=R(a[-1],b[-1]); q[d]=k
        for i,v in enumerate(b):
            a[i+d]-=k*v
        trim(a)
    return trim(q),a
def val(a,x):
    t=0
    for z in a[::-1]: t=t*x+z
    return t
def prim(a):
    return trim([R(0)]+[R(v,j+1) for j,v in enumerate(a)])
def derive_fast(n):
    return [R((-1)**(n-i)*comb(n,i)*comb(n+i,i)) for i in range(n+1)]
def derive_direct(n):
    return [R((-1)**(n-i)*comb(n,i)*prod(range(i+1,i+n+1)),prod(range(1,n+1)))
            for i in range(n+1)]
make=derive_fast if mode=="fast" else derive_direct
L=make(7); K=[]
for i in range(7):
    K=add(K,scaled(make(i),2*i+1))
assert K==[7,-336,3780,-16800,34650,-33264,12012]
assert L==[-1,56,-756,4200,-11550,16632,-12012,3432]
assert scaled(mul([-1,1],K),R(2,7))==diff(L,make(6))
assert scaled(prim(K),2)==add(L,make(6))
W0,rr=divrem(diff(K,scaled(L,49)),[-1,1])
assert not rr and W0==[-56,3024,-37800,184800,-415800,432432,-168168]
D1=[i*x for i,x in enumerate(L) if i]
D2=[i*x for i,x in enumerate(K) if i]
assert val(D1,1)==56 and val(D2,1)==1176
W1,rr=divrem(add(W0,diff(scaled(K,56),scaled(L,1176))),[-1,1])
assert not rr
assert add(prim(W0),scaled(L,56))==mul([1,-1],W0)
assert diff(diff(prim(W1),mul([1,-1],W1)),scaled(L,28))==mul([R(-55,2),28],W0)
print("Exact Legendre identities and the two common endpoint jets verified.")

def det(a):
    a=[row[:] for row in a]
    d=R(1)
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None: return R(0)
        if i!=j:
            a[j],a[i]=a[i],a[j]
            d=-d
        p=a[j][j]; d*=p
        for i in range(j+1,len(a)):
            b=a[i][j]/p
            if b:
                for k in range(j,len(a)):
                    a[i][k]-=b*a[j][k]
    return d

def f_direct(u):
    a,b=val(L,u),val(K,u)
    W,r=divrem(diff(scaled(K,a),scaled(L,b)),[-u,1])
    assert not r and W[-1]==-3432*b
    H=prim(W)
    l,h=divrem(L,W)[1],divrem(H,W)[1]
    lp=[[R(1)]]; hp=[[R(1)]]
    for j in range(5):
        lp.append(divrem(mul(lp[-1],l),W)[1])
        hp.append(divrem(mul(hp[-1],h),W)[1])
    cols=[divrem(mul(lp[5-j],hp[j]),W)[1] for j in range(6)]
    m=[[col[i] if i<len(col) else R(0) for col in cols] for i in range(6)]
    return det(m)*W[-1]**30/(a**15*(u-1)**30)

if mode=="fast":
    lcore=FP([int(x) for x in L]); kcore=FP([int(x) for x in K])
    def f_fast(u):
        a,b=lcore(u),kcore(u)
        W,r=divmod(kcore*a-lcore*b,FP([-u,1]))
        assert not r and W[6]==-3432*b
        H=FP([0]+[W[j]/(j+1) for j in range(7)])
        l,h=lcore%W,H%W
        lp=[FP([1])]; hp=[FP([1])]
        for j in range(5):
            lp.append(lp[-1]*l%W)
            hp.append(hp[-1]*h%W)
        cols=[lp[5-j]*hp[j]%W for j in range(6)]
        d=FM([[col[i] for col in cols] for i in range(6)]).det()
        q=d*W[6]**30/(a**15*(u-1)**30)
        return R(int(q.numerator),int(q.denominator))

d,s=Path("norm.exact.txt").read_text().splitlines()
num=list(map(int,s.split()))
den=int(d)
assert len(num)==121 and den>0
pol=[R(x,den) for x in num]
for u in range(-61,61):
    if u==1: continue
    got=f_fast(u) if mode=="fast" else f_direct(u)
    assert got==val(pol,u),u
print("121 exact rational quotient-determinant checks; residual degree 120.")

def remmod(a,b,p):
    a=list(a); bi=pow(b[-1],-1,p)
    while len(a)>=len(b):
        d=len(a)-len(b)
        k=a[-1]*bi%p
        for i,v in enumerate(b):
            a[i+d]=(a[i+d]-k*v)%p
        trim(a)
    return a

def gcdmod(a,b,p):
    while b:
        a,b=b,remmod(a,b,p)
    return len(a)-1

for p in (1009,1013,1019):
    assert den%p and 3432%p and 12012%p
    q=[x*pow(den,-1,p)%p for x in num]
    ls=[int(x)%p for x in L]; ks=[int(x)%p for x in K]
    kd=[int(x)%p for x in diff(K,scaled(L,49))]
    a=[i*x%p for i,x in enumerate(q) if i]
    assert q[-1]
    if mode=="fast":
        Qp=NP(q,p)
        assert Qp.gcd(Qp.derivative()).degree()==0
        for z in (ls,ks,kd,[p-1,1]):
            assert Qp.gcd(NP(z,p)).degree()==0
    else:
        for z in (a,ls,ks,kd,[p-1,1]):
            assert gcdmod(q,z,p)==0
    print("Certified residue",p,"degree 120, squarefree and guard-coprime, leading coefficient",q[-1])

import sympy as sp
x=sp.Symbol("x")
query=sp.Poly.from_list(num[::-1],x,domain=sp.ZZ)
isol=query.intervals(eps=sp.Rational(1,10)**8)
assert len(isol)==18 and all(m==1 for _,m in isol)
assert all(a<b for (a,b),m in isol)
assert all(isol[i][0][1]<isol[i+1][0][0] for i in range(17))
print("Exact real root count",len(isol))
print("Real root intervals:", "; ".join(f"({a}, {b})" for (a,b),m in isol))
print("Moving mesh four-clean exclusion and finite three-clean necessary set PASS.")
