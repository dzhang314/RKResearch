"""Exact rank-protected projection and positive pure triple identities."""
from hashlib import sha256
from pathlib import Path
import os
import sympy as S

p=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(p.parent)))
for name,tag in [
    ("erk12-f10-seven-label-true-filtration",
     "6924ef821fd7c7f2b98fac73443df7ae35ce2faa2d43e3f4df43e7045ae392ab"),
    ("erk12-f10-seven-label-single-hidden-veto",
     "34e5aee7bda1ee30b43bc501241505c979cfbdc025583f1f05c2d6a3b6fefcef"),
]:
    q=repo/name
    if not q.exists():q=p.parent/name
    assert sha256((q/"MANIFEST.sha256").read_bytes()).hexdigest()==tag
    for row in (q/"MANIFEST.sha256").read_text().splitlines():
        h,n=row.split()
        assert sha256((q/n).read_bytes()).hexdigest()==h
print("Pinned both exact seven-label source packages")

n=9
C=S.diag(0,1,2,1,-3,2,1,4,2)
M=S.Matrix(n,n,lambda i,j:(-1)**(i+j)*(i+2*j+1)if i>j else 0)
I=S.eye(n)
piv=(1,2,3)
V=S.Matrix.hstack(I[:,1]-2*I[:,6],I[:,2]+I[:,5]-3*I[:,8],I[:,3]+I[:,6])
assert V[list(piv),:]==S.eye(3)
assert C*V==V*S.diag(1,2,1)
v=S.Matrix([3,-1,0,2,-5,1,4,-6,3])
for k in (1,2,3):
    P=list(piv[:k]);B=V[:,:k]
    J=I[:,[i for i in range(n)if i not in P]]
    pi=J.T-J.T*B*I[P,:]
    C0=J.T*C*J;M0=pi*M*J
    assert pi*J==S.eye(n-k) and pi*B==S.zeros(n-k,k)
    assert pi*C==C0*pi and C*J==J*C0
    assert not any(M0[i,j]for i in range(n-k)for j in range(i,n-k))
    for j in range(5):
        assert pi*M*C**j*v==M0*C0**j*pi*v+pi*M*C**j*B*v[P,:]
print("Strict actual co-clock projection and leakage at ranks 1,2,3 with signed entries")

s,r=S.symbols("s r")
for k in (1,2):
    d1=(k+1)*(s**k*r-1)-k*(s**(k+1)*r-1)
    d2=(k+2)*(s**k*r-1)-k*(s**(k+2)*r-1)
    assert S.expand(d2-2*d1+k*s**k*r*(s-1)**2)==0
    assert d1.subs(s,0)==-1 and d1.subs(r,0)==-1
    assert S.expand(d1.subs(s,1)-(r-1))==0
# Original three pure receipts on a zero-primary row with one earlier
# live nonzero donor y1=1, before any new independent marked data.
d2=s**2/2;d3=s**3/3;d4=s**4/4
assert S.factor(d2-d3)==-s*s*(2*s-3)/6
assert S.factor(d3-d4)==-s**3*(3*s-4)/12
assert d3.subs(s,S.Rational(3,2))-d4.subs(s,S.Rational(3,2))!=0
print("Undivided third and fourth pure collision, repeated-primary ratio, zero-primary sensor veto")
for l in (3,4,5):
    m=9-l
    assert m-2-(5-l)==2
    assert m-2-(4-l)==3 if l<5 else True
    assert 5-l<m
table=[(l,k,D0)for l in (3,4,5)for k in range(l,6)for D0 in (False,True)
       if k-1-int(D0)<=l and (k>l or (k-1-int(D0)<=l-2))]
assert table==[(3,3,True),(3,4,False),(3,4,True),(3,5,True),
               (4,4,True),(4,5,False),(4,5,True),(5,5,True)]
print("Exact dual interpolation cutoffs and all eight possible first nonzero grade/rank cases")
