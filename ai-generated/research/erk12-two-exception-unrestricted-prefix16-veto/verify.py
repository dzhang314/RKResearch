"""Exact rational and outward guards for the fixed-prefix support exclusion."""
from pathlib import Path
from os import environ
from hashlib import sha256
from itertools import product
from fractions import Fraction as Q
import sys
from flint import fmpq_poly as P, arb, arb_mat
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))

def pin(name,digest):
    stand=repo/name
    mf=(stand/'MANIFEST.sha256').read_bytes()
    assert sha256(mf).hexdigest()==digest
    for line in mf.decode().splitlines():
        h,f=line.split()
        assert sha256((stand/f).read_bytes()).hexdigest()==h
    return stand

prior=pin('erk12-seventeen-two-exception-nonunit-beta',
          'f5ac164c9e287fb163c3b497253e9d55aa3205e0a015221517f63e7b286e23e5')
pin('erk12-seventeen-two-exception-second-beta-ten',
    'e587cf64877ad3ec10a4e4f9fb0301b45044956ee9fea3e999d81d429998f668')
sys.path.insert(0,str(prior))
from verify import exact_ready
from core import v,I,Z,O,act,add_calc,ck,nz,scores

W=P([0,1])
from flint import fmpq as J
def poly(x):
    return P([x])
A0=[[],[poly(J(2,3))],[poly(J(1,4)),poly(J(3,4))],
    [poly(1),poly(-3),poly(4)],[poly(-1),poly(6),poly(-4),poly(1)],
    [W*(4*W*W-13*W+12)*J(1,12),-W*W*(W-2)*J(3,4),W*W*(W-1)*J(1,3),
     -W*W*(W-3)*(W-1)*J(1,12),W*W*(W-2)*(W-1)*J(1,12)]]
def ma(a,q):
    return [sum((x*y for x,y in zip(r,q[:i],strict=True)),P()) for i,r in enumerate(a)]
c0=ma(A0,[poly(1)]*6)
D0=[6*x-c**3 for x,c in zip(ma(A0,ma(A0,c0)),c0,strict=True)]
assert c0==list(map(poly,(0,J(2,3),1,2,2)))+[W]
assert D0==list(map(poly,(0,J(-8,27),-1,4,-8)))+[W*W*(W-2)]
print('rational old six rows: exact three-chain discrepancies and double-clock determinant')

eta,y,z=(v.rational(1,200),v.rational(3,5),v.rational(7,10))
A15,q4,r3,H15,_=exact_ready(eta,y)
q3,Hz=add_calc(A15,3,z,r3,q4,H15)
A16=act(A15,q3,q4,z)
for defect in scores(A16,q3,3,9).values():
    ck(defect)
c=[sum(a,Z) for a in A16]; F,U=v.engine(A16)
g=U((((),),));D=[di-x**3 for di,x in zip(g,c,strict=True)]
h=c[2];w=c[5]/h
for i,(clock,dd) in enumerate(zip(c0,D0,strict=True)):
    def eval_poly(p):
        return sum((arb(j)*w**k for k,j in enumerate(p.coeffs())),Z)
    ck(c[i]-h*eval_poly(clock));ck(D[i]-h**3*eval_poly(dd))
for i in I:ck(D[i])
for i in range(1,6):nz(D[i]);nz(c[i]-O)
ix=(1,2,3,5)
for j,i in enumerate(ix):
    for k in ix[:j]:
        nz(c[i]-c[k])
nz(D[3]*D[4]*(D[4]-D[3]))
print('certified old rough clock groups',len(ix),'all nonunit, other old coordinates honest')

u=U(((),(),(),()))
eps=2*u[3]+u[4]-3*c[3]**5
nz(eps)
H=[(ui-x**5)/eps for ui,x in zip(u,c,strict=True)]
for j,k in zip(I,H15+[Hz],strict=True):ck(H[j]-k)
def mr(x,hh):return [x**j for j in range(8)]+[hh*x**j for j in range(3)]
M=[mr(c[i],H[i]) for i in I]
def target(m):return [v.beta(j,m) for j in range(8)]+[Z]*3
d=arb_mat(M[:-1]+[target(2)]).det()
nz(d)
for q,m in ((r3,3),(q4,4)):
    for j,e in enumerate(target(m)):
        ck(sum((q[i]*b[j] for i,b in zip(I[:-1],M[:-1],strict=True)),Z)-e)
nz(q3[-1]*(z-y))
for j,(e3,e4) in enumerate(zip(target(3),target(4),strict=True)):
    s=sum((q3[i]*(c[i]-y)*b[j] for i,b in zip(I,M,strict=True)),Z)
    ck(s-((O-y)*e3-4*e4))
print('actual width-fifteen active rows + Beta two nonzero minor:',d.str(14))
print('guarded sixteenth pivot and literal old-active moment dependence')

for n,k,expected in ((1,10,5),(2,11,36)):
    count=0
    for new in product(range(4+n),repeat=n):
        # Abstract distinct labels 0..3 are the four old rough groups.
        # Higher labels are genuinely new; allowing redundant naming is fine.
        all_groups=set(range(4))|set(new)
        squared=set(range(4))|{j for j in set(new) if j>=4 and new.count(j)>1}
        assert len(all_groups)<=k-3 and len(squared)<=k-6
        count+=1
    assert count==expected
    print('marked strength through',k,'incidence assignments',count)

from math import factorial
def L(j,m):return Q(factorial(j),factorial(j+m+1))
for j in range(10):
    for b in (Q(-3,2),Q(0),Q(2,3),Q(3,2)):
        assert L(j+1,2)-b*L(j,2)==(1-b)*L(j,2)-3*L(j,3)
        assert (1+b)*L(j+1,1)-L(j+2,1)-b*L(j,1)==2*(1-b)*L(j,2)-6*L(j,3)
    assert L(j,1)-L(j+1,1)==2*L(j,2)
print('exact rational leaf shifts; all signed old rough weights are allowed in the proof')
