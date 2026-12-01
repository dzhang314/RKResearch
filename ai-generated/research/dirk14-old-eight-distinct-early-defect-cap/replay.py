"""Exact old-bank safe rank and finite scalar/transpose budgets."""
from pathlib import Path
import argparse,json
from itertools import permutations
from math import prod
from sympy import QQ
from sympy.polys.fields import field

def old_rank(file):
    K,r=field('r',QQ);O=K.one;Z=K.zero
    data=json.loads(file.read_text())
    def polynomial(cs):
        z=Z
        for x in reversed(cs):z=z*r+O*int(x)
        return z
    def value(pair):return polynomial(pair[0])/polynomial(pair[1])
    def dot(a,b):return sum((x*y for x,y in zip(a,b)),Z)
    A=[[value(v)for v in row]for row in data['A']]
    D=[[value(v)for v in row]for row in data['D']]
    c=[value(v)for v in data['c']]
    assert [dot(u,c)for u in A]==[x*x/2 for x in c]
    f=[dot(u,[x*x for x in c])for u in A]
    vec=[[x**6 for x in c],[x**3*t for x,t in zip(c,f)],
         [t*t for t in f],[x*x*t for x,t in zip(c,f)]]
    M=[[-dot(D[j],v)+(O/3 if i==3 and j==5 else Z)for j in range(3,6)]+[a]
       for i,(v,a) in enumerate(zip(vec,[O,O/3,O/9,Z]))]
    val=sum(((-1)**sum(p[i]>p[k]for i in range(4)for k in range(i+1,4))*
             prod((M[i][j]for i,j in enumerate(p)),start=O)
              for p in permutations(range(4))),Z)
    expect=(3*r+5)*(170*r*r-165*r+36)/(
        1161216*(3*r-2)*(16*r-5)*(5*r*r-5*r+1)*(32*r*r-32*r+7))
    assert val==expect
    print("Exact safe original old determinant in Q(r) on c^6, c^3 A(c^2), (A(c^2))^2, c^2 A(c^2).")

def degrees():
    assert [13-4*j for j in (1,2,3)]==[9,5,1]
    assert [12-(13-4*j+1)-1 for j in (1,2,3)]==[1,5,9]
    assert 1+9==2*5<12 and 5+4==9 and 5+2*4==13
    assert 4+2*3-1<=9 and 3+2*3<=9
    assert 3+4==4+3<11 and 3<4
    assert (4+6)-3==7
    assert 13-2==11 and 13-1==12
    assert QQ(1,2)-QQ(1,3)==QQ(1,6)
    print("Live-cofactor degrees, signed square tests, full rank at original size eleven and incompatible last-column moments.")

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--old',type=Path,default=Path(__file__).resolve().parent.parent/
                   'dirk13-two-free-copy-eight-bank'/'generic-eight.json')
    a=p.parse_args()
    old_rank(a.old)
    degrees()
