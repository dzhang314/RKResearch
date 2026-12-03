"""Independent exact rational replay of physical moment coordinates."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

def mul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out
def val(a,x):
    y=Q(0)
    for c in a[::-1]:
        y=x*y+c
    return y
def integ(a,x,y):
    return sum(c*(y**(j+1)-x**(j+1))/(j+1) for j,c in enumerate(a))
def nodal(x):
    p=[Q(1)]
    for c in x:
        p=mul(p,[-c,Q(1)])
    return p
def card(x,i):
    d=x[i]
    out=nodal(x[:i]+x[i+1:])
    return [z/val(out,d) for z in out]
def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-c[(i+1)%3]*b[(i+2)%3]) for i in range(3))

frame_count=pair_count=0
for clocks in ([Q(0),Q(-2),Q(11,7),Q(1)], [Q(1,2),Q(3,2),Q(-2,3),Q(1)]):
    weights=[Q(1,7),Q(-3,7),Q(4,11),Q(-2,11)]
    cards=[card(clocks,j) for j in range(4)]
    def frame(v):
        return [sum(l*(1-c)**j*y for l,c,y in zip(weights,clocks,v)) for j in range(1,4)]
    assert det(*[frame([Q(i==j) for i in range(4)]) for j in range(3)]) != 0
    root=[Q(-4,3),Q(-1,2),Q(0),Q(1,3),Q(2,3),Q(6,5),Q(5,2)]
    kv={};dv={}
    for s in root:
        # One atom in the inner functional, computed by integrating each
        # actual raw cardinal over the real segment (possibly reversed).
        v=[integ(p,s,Q(1))/l for p,l in zip(cards,weights)]
        u=[val(p,s)/l for p,l in zip(cards,weights)]
        kv[s]=[c/(1-s) for c in frame(v)]
        dv[s]=[c/(1-s) for c in frame(u)]
        frame_count+=1
        assert kv[s]==[(1-s)**j/(j+1) for j in range(1,4)]
        assert dv[s]==[(1-s)**j for j in range(3)]
    for s,t in combinations(root,2):
        for c,z in ((s,t),(t,s)):
            S,T=1-c,1-z
            assert det(kv[c],dv[c],kv[z])==S*S*T*(T-S)**2/24!=0
            pair_count+=1
print("exact separate physical raw-cardinal atom frames and oriented pairs:",frame_count,pair_count)
x=[Q(-2),Q(-1,2),Q(3,11),Q(7,9),Q(2)]
p=mul([Q(0),Q(1),Q(-1)],mul(nodal(x),nodal(x)))
assert len(p)==13 and all(val(p,t)==0 for t in x+[Q(0),Q(1)])
assert integ(p,Q(0),Q(1))>0
print("exact exterior signed-site degree-twelve positive test")
