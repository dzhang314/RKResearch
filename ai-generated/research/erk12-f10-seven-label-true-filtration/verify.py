"""Exact undivided group-gate and strict latest-section replays."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import os
import subprocess
import sys
import sympy as S

p=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(p.parent)))
old=repo/"erk12-four-contact-eight-slot-high-label-veto"
assert sha256((old/"early.py").read_bytes()).hexdigest()=="8e22af70aa265f2e2f6208a9c7f277b87f93349a3e8223fd7f6b03eb6f7503b6"
assert sha256((old/"early.log").read_bytes()).hexdigest()=="02a91fc9125ddd51c155c78413ec2ce67ba13f227e63dfae0f08c4fdc0b7b2cc"
assert subprocess.check_output([sys.executable,"-B",str(old/"early.py")])==(old/"early.log").read_bytes()
print("Pinned original normalized regular/rough-zero gates: exact cold replay")

s,r=S.symbols("s r")
for k in (1,2):
    first=(k+1)*(s**k*r-1)-k*(s**(k+1)*r-1)
    second=(k+2)*(s**k*r-1)-k*(s**(k+2)*r-1)
    assert S.factor(second-2*first)==-k*s**k*r*(s-1)**2
    assert first.subs(r,0)==-1 and first.subs(s,0)==-1
# Three marked reads at a possible zero-primary sensor before second rough:
# a*(y^j) = x^(j+1)*l/(j+1), j=1,2,3.
x,y,a,l=S.symbols("x y a l")
eq=[(j+1)*a*y**j-x**(j+1)*l for j in (1,2,3)]
assert S.expand(2*eq[1]-3*y*eq[0]-l*x*x*(3*y-2*x))==0
assert S.expand(2*eq[2]-4*y*y*eq[0]-2*l*x*x*(2*y*y-x*x))==0
assert S.factor((2*eq[2]-4*y*y*eq[0]).subs(x,3*y/2))==-9*l*y**4/8
print("Undivided collision in both consecutive pure triples; nonzero-clock sensor sterile")
def minus(A,B):return [a-b for a,b in zip(A,B,strict=True)]
def plus(A,B):return [a+b for a,b in zip(A,B,strict=True)]
I=tuple(range(9))
M=[[(-1)**(i+j)*(2*i+3*j+1) if j<i else 0 for j in I]for i in I]
lam=[(-1)**i*(i*i+1) for i in I]
def mkrows():
    for a,b in combinations(I,2):
        yield 0,(a,b),()
    for a in I:
        for b in combinations([j for j in I if j!=a],2):
            yield 1,(a,),(b,)
    for a in combinations(I,3):
        yield 2,(),(a,)
    for a,b,c,d in combinations(I,4):
        for A,B in (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))):
            yield 3,(),(A,B)
def mv(A,v):
    return [sum(x*y for x,y in zip(r,v,strict=True))for r in A]
count=[0]*4
for kind,ghosts,groups0 in mkrows():
    count[kind]+=1
    omit=set(ghosts).union(*(set(g)for g in groups0))
    groups=sorted([*groups0,*[(a,)for a in I if a not in omit]],key=max)
    assert len(groups)==7
    marks=[5,-3,0,1,7,-1,12]
    C=[99+g for g in I]
    for g,x in zip(groups,marks,strict=True):
        for i in g:C[i]=x
    last=[max(g)for g in groups]
    pool=lambda v:[sum(v[i]for i in g)for g in groups]
    def sec(v):
        dest=[0]*9
        for i,a in zip(last,v,strict=True):dest[i]=a
        return dest
    assert pool(sec(marks))==marks
    R=[[sum(M[i][j]for i in g)for j in last]for g in groups]
    assert all(not R[i][j]for i in range(7)for j in range(i,7))
    b=pool(lam);L=minus(lam,sec(b))
    assert not any(pool(L))
    for j in range(4):
        Cj=lambda v:[x**j*y for x,y in zip(C,v,strict=True)]
        dj=[x**j*y for x,y in zip(marks,b,strict=True)]
        assert sec(dj)==Cj(sec(b))
        assert pool(mv(M,Cj(lam)))==plus(mv(R,dj),pool(mv(M,Cj(L))))
assert count==[36,252,84,378]
print("All 750 two-loss chronologies: strict latest section and actual signed pure decomposition")
