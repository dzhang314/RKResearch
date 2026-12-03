"""Actual rooted old measurements and low source minors at all four singular fibres."""
from itertools import combinations
from front import *
from rooted import graft, multi, density, phi_stage, phi_vec, key
def inspect(which,label,gen,rec):
    f=geom(which=which)
    bank=gen(6); ev=rec(f["A"]); seen=0; v6=[]
    for j in range(1,7):
        for t in bank[j]:
            v=ev(t);seen+=1
            eta=O
            for ch in t:eta/=density(ch)
            p=[dot(row,v)for row in f["D"]]
            for i,c in zip(f["phys"],f["old"],strict=True):zr(v[i]-eta*c**(j-1))
            for k,p0 in enumerate(p):zr(p0-(eta if k==j-1 else Z))
            if j==6:v6.append((key(t),[dot(q,v) for q in f["Q"][:2]]))
    assert seen==37
    x,y,d=next((a,b,c)for (a,u),(b,v) in combinations(v6,2)if 0 not in(c:=det2(u,v)))
    print(which,label,"37 original rooted inputs, source minor",x,y,d.str(18))
if __name__=="__main__":
    for i in range(4):
        geom(True,which=i)
        inspect(i,"leaf-graft",graft,phi_stage)
        inspect(i,"multisets",multi,phi_vec)
