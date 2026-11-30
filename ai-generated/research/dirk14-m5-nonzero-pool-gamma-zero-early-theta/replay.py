#!/usr/bin/env python3
"""Exact 120-order first-three affine obstruction and pinned stage-floor check."""
from itertools import permutations
from pathlib import Path
from os import environ
from hashlib import sha256
from math import comb,isqrt
from algebra import lin,det_int,det_mod,crt_col

h=Path(__file__).resolve().parent
repo=Path(environ.get("RK_M5_REPO",h.parents[2]))
for line in (h/"FLOOR.tsv").read_text().splitlines()[1:]:
    path,digest=line.split("\t")
    assert sha256((repo/path).read_bytes()).hexdigest()==digest,path
print("Existing unrestricted all-tree DIRK14 stage floor: pinned source verified.")
D=[1,-27,225,-825,1485,-1287,429]
L=[(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
assert [56*c for c in D]==[i*L[i] for i in range(1,8)]
EXPECTED={1237:(82,196),1361:(67,205),202751:(101980,18913),202987:(187978,65220)}
for p,expect in EXPECTED.items():
    assert all(p%i for i in range(2,isqrt(p)+1)) and p>429
    roots=[z for z in range(p) if lin(D,z)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    inv=lambda x:pow(x%p,-1,p)
    d1=d2=1;count=0
    def det(M):
        v=det_mod(M,p)
        assert v==det_int(M)%p
        return v
    def solve(M,t):
        d=det(M);assert d
        x=[det(crt_col(M,j,t))*inv(d)%p for j in range(len(t))]
        assert all(sum(u*v for u,v in zip(row,x))%p==s%p for row,s in zip(M,t))
        return x
    def interp(a,b,al,be,c):return ((b-c)*al+(c-a)*be)*inv(b-a)%p
    for a,b,c in permutations(roots,3):
        assert (2*a-b)%p and (2*b-a)%p
        wa=a**3*inv(6)%p;wb=b**3*(2*a-b)*inv(6*(2*b-a))%p
        assert wa and wb
        e=3*a*inv(2)%p
        rowb=solve([[a,b],[a*a,b*b]],[b*b*inv(2)%p,(b**3*inv(3)+wb)%p])
        assert (rowb[0]*a**3+rowb[1]*b**3-b**4*inv(4)-e*wb)%p==0
        q4a=(a**5*inv(2)-a**5*inv(5))*inv(wa)%p
        q4b=(rowb[0]*a**4+rowb[1]*b**4-b**5*inv(5))*inv(wb)%p
        qWb=(rowb[0]*wa+rowb[1]*wb)*inv(wb)%p
        q4=interp(a,b,q4a,q4b,c)
        qW=interp(a,b,a*inv(2)%p,qWb,c)
        abcs=(a,b,c)
        M=[[x**k for x in abcs] for k in (1,2,3)]
        m0=solve(M,[c*c*inv(2),c**3*inv(3),c**4*inv(4)])
        m1=solve(M,[0,1,e])
        v=(sum(x*w**4 for x,w in zip(m1,abcs))-q4)%p
        assert v
        u=(c**5*inv(5)-sum(x*w**4 for x,w in zip(m0,abcs)))*inv(v)%p
        diff=(sum((x+u*y)*w for x,y,w in zip(m0,m1,(wa,wb,u)))-u*qW)%p
        assert diff,(p,a,b,c)
        d1=d1*v%p;d2=d2*diff%p;count+=1
    assert count==120 and (d1,d2)==expect
    print(f"{p}: 120 ordered distinct proper triples; pivot and last-read products {(d1,d2)}.")
print("Independent integer Bareiss and modular elimination agree, with no third-head division.")
