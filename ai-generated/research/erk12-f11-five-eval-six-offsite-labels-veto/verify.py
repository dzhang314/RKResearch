"""Six-label moment ledger and a true strict, nonliteral triple quotient."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import prod
from os import environ
from pathlib import Path
from subprocess import check_output
from sys import executable
import sympy as S

here=Path(__file__).resolve().parent
bases=[here.parent,Path(environ.get("RK_RESEARCH_DIR",here.parent))]
def locate(n):
    return next(p/n for p in bases if (p/n).is_dir())
for line in (here/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    p=locate(n)
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for record in m.decode().splitlines():
        d,f=record.split()
        assert sha256((p/f).read_bytes()).hexdigest()==d
p=locate("erk12-f11-dense-six-tight-suffix-cap")
head=locate("erk12-f11-real-dense-six-three-contacts")
log=check_output([executable,"-B",str(p/"lobatto.py")],
                 env={**environ,"F11_FORWARD_DIR":str(head)})
assert log==(p/"lobatto.log").read_bytes()
print(log.decode(),end="")

# The shape-independent six-label ledger under precisely the chronological costs used.
for k,d in ((2,1),(2,2),(3,0),(3,1),(4,0)):
    assert 5-(5-k)==k and 5+(k+d)+(6-k-d)==11
    assert d+(k-2)+(6-k-d)==4
    assert (k+d,7-k-d) in ((3,4),(4,3))
X=S.Symbol("X")
V=list(map(F,("-3/2","-1/4","1/6","3/8","6/7","1")))
Np=[prod(x-y for y in V if x!=y) for x in V]
for j in range(5):
    assert sum(x**j/n for x,n in zip(V,Np,strict=True))==0
a=S.symbols("h0:6")
r=S.symbols("r")
H=sum(a[i]*X**i for i in range(6))
N=prod(X-x for x in V)
J=(X-r)*H-a[5]*N
assert S.Poly(J,X).degree()<=5 and S.expand(J.subs(X,r)+a[5]*N.subs(X,r))==0
# A cancelling group still has its genuine physical pure and paired products.
lam=[F(2),F(-2),F(0)]
act=[F(3),F(7),F(-2)]
v=[F(1),F(4),F(-5)]
assert sum(lam)==sum(v)==0
assert sum(z*u for z,u in zip(lam,act,strict=True))==-8
assert sum(z*u for z,u in zip(v,act,strict=True))==41
# At a group where actuation is constant the identity is valid through zero mass.
for act in ([F(3)]*3,[F(0)]*3):
    for lam in ([F(2),F(-2),F(0)],[F(2),F(-3),F(1,2)]):
        a=sum(l*u for l,u in zip(lam,act,strict=True))
        g=sum(l*u for l,u in zip(v,act,strict=True))
        assert sum(lam)*g==sum(v)*a
print("literal cancelling group pools, distinct inactive-site evaluation and exact cost ledger pass")

# Six causal chain donors, three distinct affine rows at equal clock,
# then a final row reading all three with independent literal weights.
z=F(0)
rows=[[]]+[[F(i==j+1)for j in range(i)]for i in range(1,6)]
for h in range(3):
    rows.append([z,F(1),z,z,F(h),F(-h)]+[z]*h)
rows.append([z,z,z,z,z,z,F(1),F(2),F(4)])
b=[F(i+1,13)for i in range(10)]
v=[z]*6+[F(1),F(-2),F(1),z]
assert len({tuple(r+[z]*(10-len(r))) for r in rows[6:9]})==3
assert [sum(r)for r in rows[6:9]]==[1,1,1]
assert all(sum(u*(row[j]if j<len(row)else z)for u,row in zip(v,rows,strict=True))==0 for j in range(10))
# Delete index 8 with strict recovery Y8=2Y7-Y6.
keep=[i for i in range(10)if i!=8]
prows=[[rows[i][j]+(rows[i][8]*(F(-1)if j==6 else F(2)if j==7 else z)
                    if i>8 else z)for j in keep if j<i]for i in keep]
pb=[b[i]+b[8]*(F(-1)if i==6 else F(2)if i==7 else z)for i in keep]
assert [len(r)for r in prows]==list(range(9))
assert prows[-1][6:]==[F(-3),F(10)]
records=[(1,())]
def forms(n,k=0):
    if n==0:
        yield ()
    else:
        for j in range(k,len(records)):
            sz,t=records[j]
            if sz>n:
                break
            for u in forms(n-sz,j):
                yield (t,)+u
for n in range(2,13):
    batch=list(forms(n-1))
    assert len(set(batch))==len(batch)
    records.extend((n,t)for t in batch)
assert len(records)==7813
def evaluate(A,b):
    @lru_cache(None)
    def stage(t):
        ts=[stage(u)for u in t]
        return [prod(sum(a*v for a,v in zip(row,y))for y in ts)
                for row in A]
    return lambda t:sum(a*v for a,v in zip(b,stage(t),strict=True))
f,g=evaluate(rows,b),evaluate(prows,pb)
assert all(f(t)==g(t)for _,t in records)
chain=()
for _ in range(5):
    chain=(chain,)
tree=(chain,chain)
assert f(tree)-g(tree)==F(18,13)
print("strict nonliteral triple quotient: all 7813 original weights equal; size-13 two-large-child difference 18/13")
