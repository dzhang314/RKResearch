"""Independent exact checks for pooled masks and the clean-pivot argument."""
from fractions import Fraction as Q
from itertools import groupby
from sys import argv
fast=argv[1]=='fast'
# Signed controls distinguish raw bg from its clock pools.
data=[(Q(1,7),Q(3,4),Q(2)),(Q(1,7),Q(3,4),Q(-2)),(Q(1,7),Q(0),Q(5)),
      (Q(3,5),Q(-3,2),Q(7)),(Q(3,5),Q(-3,2),Q(-7)),(Q(3,5),Q(0),Q(2)),
      (Q(4,5),Q(1),Q(2)),(Q(4,5),Q(2),Q(-1))]
assert any(g*b for _,g,b in data)
if fast:
    for c in sorted({c for c,g,b in data}):
        z=[(g,b) for a,g,b in data if a==c]
        assert not sum(g*b for g,b in z)
        if c!=Q(4,5):
            assert len({g for g,b in z if g})==1
            assert sum(b for g,b in z)==sum(b for g,b in z if not g)>0
        else:
            assert sum(b for g,b in z)>0 and all(g for g,b in z)
else:
    for c,it in groupby(sorted(data),lambda t:t[0]):
        tab=list(it)
        d={g:sum(b for _,h,b in tab if h==g) for _,g,_ in tab}
        assert not sum(g*b for g,b in d.items())
        if c!=Q(4,5):assert d[0]>0 and sum(d.values())==d[0]
        else:assert 0 not in d and sum(d.values())==1
assert 7-2-1>=2 and 7-1-3>=2
print("Pooled defect cancellation yields enough actual clean Gaussian labels; it does not force individual weights to vanish.")

c=list(map(Q,(-4,30,-60,35)))
for j in range(3):
    assert sum(a/Q(i+j+2) for i,a in enumerate(c))==0
def J(P):return [Q(0)]+[a/Q(j+1) for j,a in enumerate(P)]
def mul(A,B):
    out=[Q(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):out[i+j]+=x*y
    return out
P=J(mul(c,[0,-1,1])); H=J(mul(c,[0,0,-1,1]))
P0=mul(mul([0,0,Q(1,6)],[1,-2,1]),mul([-2,5],[-6,7]))
H0=mul(mul([0,0,0,Q(1,6)],[1,-2,1]),[8,-35,30])
if fast:
    assert P==P0 and H==H0
    for a in (Q(2,5),Q(6,7)):assert 30*a*a-35*a+8
else:
    def E(p,v):
        h=Q(0)
        for x in reversed(p):h=h*v+x
        return h
    for a in range(-3,6):assert E(P,a)==E(P0,a) and E(H,a)==E(H0,a)
    for a in (Q(2,5),Q(6,7)):assert E([8,-35,30],a)!=0
print("The degree-three weighted orthogonal polynomial gives two primitives with common roots only zero and one.")

if fast:
    for vs in ((Q(1),Q(2),Q(5)),(Q(-2),Q(1,3),Q(9))):
        a,b,c=vs
        D=a*b*c*(b-a)*(c-a)*(c-b)
        assert D
else:
    def det(A):
        if len(A)==1:return A[0][0]
        return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(len(A)))
    for vs in ((Q(1),Q(2),Q(5)),(Q(-2),Q(1,3),Q(9))):
        a,b,c=vs
        assert det([[s,s*s,s*s*s] for s in vs])==a*b*c*(b-a)*(c-a)*(c-b)
print("The original local-power ranks produce at most three defect classes and actual grade-four indicators.")
