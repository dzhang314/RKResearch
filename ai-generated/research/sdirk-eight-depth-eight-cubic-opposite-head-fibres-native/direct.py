"""Reconstruct the kernel from discrete paid words, with an independent Fraction Euclidean certificate."""
from fractions import Fraction as Q
from functools import reduce
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import product
from math import gcd,lcm
from pathlib import Path
import json

here=Path(__file__).resolve().parent
path=here.parent/'sdirk-eight-depth-eight-all-middle-two-ended-words-native'/'direct.py'
spec=spec_from_file_location('paid_words',path);old=module_from_spec(spec);spec.loader.exec_module(old)

def clean(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    return p
def add(p,q):
    return clean([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))])
def scale(s,p):return clean([s*x for x in p])
def sub(p,q):return add(p,scale(-1,q))
def mul(p,q):
    h=[0]*(len(p)+len(q))
    for i,x in enumerate(p):
        for j,y in enumerate(q):h[i+j]+=x*y
    return clean(h)
def read(p,x):
    s=0
    for a in reversed(p):s=a+x*s
    return s
def lag(vals):
    p=[]
    for x,y in vals:
        z,d=[1],1
        for v,_ in vals:
            if v!=x:z=mul(z,[-v,1]);d*=x-v
        p=add(p,scale(Q(y,d),z))
    return p
def divides(p,q):
    s=[]
    while p and len(p)>=len(q):
        m=[0]*(len(p)-len(q))+[Q(p[-1],q[-1])]
        s=add(s,m);p=sub(p,mul(m,q))
    return s,p
def ext(p,q):
    a,c,b,d=[1],[],[],[1]
    while q:
        k,r=divides(p,q);p,q=q,r
        a,c=c,sub(a,mul(k,c))
        b,d=d,sub(b,mul(k,d))
    assert len(p)==1
    return scale(1/Q(p[0]),a),scale(1/Q(p[0]),b)
def isum(*polys):return reduce(add,polys,[])
def ints(p):
    assert all(int(x)==x for x in p)
    return [int(x) for x in p]
def primitive(p):
    p=ints(p);c=reduce(gcd,p)
    return [a//c for a in p],c
def cubic(X,Y,Z):
    return isum(scale(2,mul(mul(Y,Y),Z)),scale(-8,mul(X,mul(Z,Z))),scale(6,mul(X,mul(Y,Z))),
                scale(12,mul(mul(X,X),Z)),mul(mul(X,X),Y))

def main():
    # Ratios 2,1,0 give three separate basis coordinates. No tested
    # physical ratio or diagonal is assumed to lie on this grid.
    ratios=[2,1,0];gs=[-2,-1,1,2];samples=[[[] for i in range(3)] for j in range(3)]
    for g in gs:
        keys=[8*g*g,2*g,-2];w=(('N',g),)*3
        for j,i in product(range(3),repeat=2):
            z=40320*old.physical_model(g,g*ratios[i],g*ratios[j],w)
            samples[j][i].append((g,z/(g**6*keys[i]*keys[j])))
    B=[[ints(lag(col)) for col in row] for row in samples]
    assert all(B[i][j]==B[j][i] for i,j in product(range(3),repeat=2))
    assert all(len(h)==4 for row in B for h in row)
    def coeffs(g,x):return [2*g*g*x*x*(x-1),-2*g*x*(2*x-1)*(x-2),(x-1)**2*(x-2)]
    for g,u,v in product(range(-6,8),range(-1,3),range(-1,3)):
        p=coeffs(g,u);q=coeffs(g,v)
        x=sum(q[i]*read(B[i][j],g)*p[j] for i,j in product(range(3),repeat=2))
        assert g**6*x==40320*old.physical_model(g,g*u,g*v,(('N',g),)*3)
    print('nine moment-kernel entries via four full-degree original-word interpolation sites; 224 exact cubic comparisons on a degree-complete grid')
    # This independent polynomial identity is in one unconstrained parameter.
    assert not cubic([0,0,-2,2],[0,-4,10,-4],[-2,5,-4,1])
    cross=[sub(mul(B[0][(j+1)%3],B[1][(j+2)%3]),mul(B[0][(j+2)%3],B[1][(j+1)%3])) for j in range(3)]
    det=isum(*(mul(a,b) for a,b in zip(B[2],cross)))
    raw=cubic(cross[0],mul([0,1],cross[1]),mul([0,0,1],cross[2]))
    P,c=primitive(det);R,d=primitive(raw)
    assert (c,d,len(P)-1,len(R)-1)==(56,2107392,9,22)
    A,C=ext(P,R);D=reduce(lcm,[x.denominator for x in A+C],1)
    A,C=ints(scale(D,A)),ints(scale(D,C))
    assert D==22664691 and add(mul(A,P),mul(C,R))==[D]
    assert (len(A)-1,len(C)-1)==(21,8)
    print('univariate determinant/polar degrees 9/22; primitive contents 56/2107392; two original Bezout multipliers have degrees 21/8 and exact constant 22664691')
    data=[B,P,R,A,C,D]
    print('coefficient digest:',sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest())

if __name__=='__main__':
    main()
