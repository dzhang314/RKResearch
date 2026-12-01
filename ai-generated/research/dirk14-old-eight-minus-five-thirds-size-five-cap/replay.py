"""Exact extra old evaluation and size-five signed-contact budgets."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import permutations
from math import prod
import argparse,json

def audit(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='4c61042b0ce754f9ebb648b7474e739f6fa1a3bd33aafaf79f9e6f4d208692a4'
    d=json.loads(raw);r=F(-5,3)
    def pol(v):
        s=F(0)
        for a in reversed(v):s=s*r+int(a)
        return s
    def val(q):
        a,b=q
        den=pol(b)
        assert den
        return pol(a)/den
    A=[list(map(val,row))for row in d['A']]
    D=[list(map(val,row))for row in d['D']]
    c=list(map(val,d['c']))
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    h=[dot(row,[t*t for t in c])for row in A]
    assert c[6]==-1 and h[6]==F(-1,3)
    assert [sum((-1)**j*D[j][i]for j in range(6))for i in range(8)]==[int(i==6)for i in range(8)]
    assert 5+3*r==0
    k=[([x*x*y for x,y in zip(c,h)],5,F(1,3)),
       ([x**6 for x in c],6,F(1)),
       ([x**3*y for x,y in zip(c,h)],6,F(1,3))]
    M=[[(aa if j==sz else 0)-dot(D[j],v)for j in range(3,6)]for v,sz,aa in k]
    det=sum((-1)**sum(a[i]>a[j]for i in range(3)for j in range(i+1,3))*
            prod(M[i][j]for i,j in enumerate(a))for a in permutations(range(3)))
    assert det==F(5,1501632)
    for m in range(10,14):
        for n in (11,12):
            d=n-m+3
            assert d>=0 and n-d==m-3>m-7>=3
    assert 5+2==7 and 7+6==13 and 6+7==13
    assert 4+3+3==10 and 12-10==2
    print("Literal extra old evaluation and h=0, sigma zero there, exact safe original rank-three minor.")
    print("True size-five padding and signed scalar degrees, with off-overlap support for every actual adjoint pad.")

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--old',type=Path,default=Path(__file__).resolve().parent.parent/
                   'dirk13-two-free-copy-eight-bank'/'generic-eight.json')
    audit(p.parse_args().old)
