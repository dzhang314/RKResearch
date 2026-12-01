"""Exact old ratios, original size-seven projection and correlated amplitude."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from math import prod
import argparse,json

def trees(n):
    by=[[],[()]]
    sz={():1}
    def fold(pool,k,j):
        if not k:yield ();return
        for i in range(j,len(pool)):
            t=pool[i]
            if sz[t]>k:break
            for u in fold(pool,k-sz[t],i):yield (t,*u)
    for j in range(2,n+1):
        row=list(fold([t for a in by for t in a],j-1,0))
        by.append(row);sz.update({t:j for t in row})
    return by,sz

def det(M):
    n=len(M)
    return sum((-1)**sum(a[i]>a[j]for i in range(n)for j in range(i+1,n))*
               prod(M[i][j]for i,j in enumerate(a))for a in permutations(range(n)))

def audit(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='4c61042b0ce754f9ebb648b7474e739f6fa1a3bd33aafaf79f9e6f4d208692a4'
    a=json.loads(raw);r=F(-5,3)
    def pol(p):
        t=F(0)
        for z in reversed(p):t=t*r+int(z)
        return t
    def cv(u):p,q=u;return pol(p)/pol(q)
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    A=[list(map(cv,r))for r in a['A']]
    D=[list(map(cv,r))for r in a['D']]
    c=list(map(cv,a['c']));ac=lambda u:[dot(t,u)for t in A];dc=lambda u:[dot(t,u)for t in D]
    q=lambda j:[z**j for z in c]
    def rem(u,j,f):
        d=dc(u)
        return [(f if k==j else 0)-(d[k]if k<6 else 0)for k in range(3,7)]
    h0=ac(q(2));h=[u-v/3 for u,v in zip(h0,q(3))]
    v=[x*x*y for x,y in zip(c,h)]
    lam=dc(v)[5]/6
    assert lam==F(3,5372)
    S=[rem([x*x*y for x,y in zip(c,h0)],5,F(1,3)),rem(q(6),6,F(1)),
       rem([x**3*y for x,y in zip(c,h0)],6,F(1,3))]
    assert det([a[:3]for a in S])==F(5,1501632)
    by,n=trees(7);P={():F(1)};V={():[F(1)]*8};count=0
    for k in range(1,8):
        for t in by[k]:
            if t:
                P[t]=prod(P[w]/n[w]for w in t)
                V[t]=[prod(ac(V[w])[i]for w in t)for i in range(8)]
            if all(n[w]<=5 for w in t):
                count+=1
                assert det(S+[rem(V[t],k-1,P[t])])==0
    assert count==65
    pe=rem(ac(q(5)),6,F(1,6));av=dc(ac(v))
    pf=[6*z+(av[j]/lam if j<6 else 0)for z,j in zip(pe,range(3,7))]
    A0,A1=det(S+[pe]),det(S+[pf])
    assert A0==F(71,665612288) and A1==-F(1,1418208)
    k=A1/A0
    assert k==-F(1408,213)
    E=F(1,6)-ac(q(5))[6]
    assert E==-F(71,264) and E*k==F(16,9)
    assert (5+3*r)==0 and h[6]==0
    print("65 true safe old profile rows at -5/3, rank three, live missing mode and scale-free tie -1408/213.")
    print("Extra evaluation amplitude and exact k times old missing row = F at gamma.")
    print("Physical two-contact and true mixed size-six+size-seven grade budgets.")

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--old',type=Path,default=Path(__file__).resolve().parent.parent/
                   'dirk13-two-free-copy-eight-bank'/'generic-eight.json')
    audit(p.parse_args().old)
