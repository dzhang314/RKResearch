"""Original F9 source ranks and exact arithmetic for the symmetric veto."""
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import os,sys
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-centered-fifth-retained-endpoint-eight"
if not base.exists():base=here.parent/base.name
pin="25bc3e9943442ba48518184f9cb7cfabd4ab5909e662718970a6fb6e57e3853a"
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()==pin
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,n=line.split()
    assert sha256((base/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from kernel import A0,D,chi,psi,sF,f_norm,rank,dot,hor,multi,size,K,Z,O,sig,theta,kbox,I
from build import pad,pmul

def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    T=[[],[()]]
    for j in range(2,n+1):T.append(sorted({v for t in T[-1]for v in grow(t)}))
    return T
@lru_cache(None)
def independent(t):
    vals=[]
    for row in A0:
        v=O
        for u in t:
            y=Z
            for j,a in enumerate(row):y+=a*independent(u)[j]
            v*=size(u)*y
        vals.append(v)
    return vals
for name,all_t,ph in (("Root multiset",multi(9),f_norm),
                      ("Leaf graft",graft(9),independent)):
    ranks=[]
    sources=[]
    for n,T in enumerate(all_t[1:],1):
        for t in T:
            if any(size(u)>4 for u in t):continue
            f=pad([-dot(row,ph(t))for row in D],9)
            f[n-1]+=O
            assert all(not hor(f,x)for x in (Z,O,sig))
            if any(f):sources.append(f)
        if n>=6:ranks.append(rank(sources))
    assert ranks==[2,4,5,6]
    print(name+": genuine no-large-child spans through sizes 6,7,8,9:",ranks)
X=[sum(u,Z)for u in A0]
for j in range(3):
    f=[-dot(row,[x**j*v for x,v in zip(X,sF,strict=True)])for row in D]
    assert all(not hor(f,x)for x in (Z,O,sig))
assert not any(dot(row,psi)for row in D) and dot(chi,psi)==O
print("Actual marked size-six center old sources vanish at the three contacts")
d=F(1,4)
m=[d/(4**(j+1)*(2*j+3))-F(1,4**(j+2)*(2*j+5))for j in range(4)]
p=[F(5,528),-F(5,22),F(1)]
assert all(sum(v*m[j+k]for j,v in enumerate(p))==0 for k in (0,1))
assert m[0]*m[2]-m[1]**2>0
def val(p,x):
    z=x*0
    for c in reversed(p):z=z*x+c
    return z
assert val(p,d)==F(1,66)
assert val([K(str(x))for x in p],(K("1/2")-sig)**2)
s=(I("1/2")-kbox(sig))**2
assert I("0.00269")<val([I(x)for x in p],s)<I("0.00270")
assert I("0.31")<kbox(sig)<I("0.32")
print("Positive-measure Jacobi quadratic: 5/528 - 5Y/22 + Y^2; both poles guarded")
for n in range(12):
    J1=F(1,(n+1)*(n+2))
    J2=J1/(n+3)
    J3=J2/(n+4)
    assert F(1,(n+1)*(n+3))==J1-J2
    assert F(1,(n+1)*(n+4))==J1-2*J2+2*J3
# Check the on-mesh determinant after the symmetric square and first mark.
for s in (F(1,4),F(3,10),F(2,3),F(-3,2)):
    M=[F(1,2)-s,(1-s)/2,(1-s)/2]
    assert M[0]*M[2]-M[1]**2==-s*(1-s)/4
print("Original Fubini adjoints and on-mesh 2-by-2 determinant checked")
