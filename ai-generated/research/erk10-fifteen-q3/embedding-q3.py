#!/usr/bin/env python3
"""Direct Q3 Hensel homomorphism from the literal monic coefficient tower."""
from fractions import Fraction as F
from pathlib import Path
import json,sys

INF=1_000_000
def v_int(x):
    if not x:return INF
    v=0
    while x%3==0:x//=3;v+=1
    return v
def v3(x):return v_int(x.numerator)-v_int(x.denominator) if x else INF
def modq(x,n):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,n)%n

class Ball:
    def __init__(self,center,precision=INF):self.x=F(center);self.p=precision
    @staticmethod
    def put(x):return x if isinstance(x,Ball) else Ball(x)
    def __add__(self,y):
        y=Ball.put(y);return Ball(self.x+y.x,min(self.p,y.p))
    __radd__=__add__
    def __neg__(self):return Ball(-self.x,self.p)
    def __sub__(self,y):return self+-Ball.put(y)
    def __rsub__(self,y):return Ball.put(y)+-self
    def __mul__(self,y):
        y=Ball.put(y)
        return Ball(self.x*y.x,min(INF,self.p+v3(y.x),y.p+v3(self.x),self.p+y.p))
    __rmul__=__mul__
    def inv(self):
        v=v3(self.x)
        assert v<self.p
        return Ball(1/self.x,min(INF,self.p-2*v))
    def __truediv__(self,y):return self*Ball.put(y).inv()
    def signature(self):
        v=v3(self.x)
        assert v<self.p
        return v,modq(self.x/F(3)**v,3)
def ev(p,a):
    t=0
    for u in p[::-1]:t=u+a*t
    return t
def root(p,a,prec):
    pp=[i*x for i,x in enumerate(p)if i]
    p3=3
    assert ev(p,a)%3==0 and ev(pp,a)%3!=0
    for _ in range(1,prec):
        a+=p3*((-ev(p,a)//p3)*pow(ev(pp,a),-1,3)%3)
        p3*=3
        assert ev(p,a)%p3==0
    return Ball(a,prec)
def verify(data):
    U=list(map(F,data['relations']['R']))
    assert len(U)==4 and U[-1]==1
    v=min(v3(u)for u in U)
    P=[u/(F(3)**v)for u in U]
    P=[modq(u,3**70)for u in P]
    # Finite roots 0 and 2, projective infinity with simple reciprocal root.
    assert P[-1]%3==0 and P[-2]%3!=0
    R=root(P,0,70); g=root(P,2,70); h=root(P[::-1],0,70).inv()
    assert (R-g).signature() and (R-h).signature() and (g-h).signature()
    G=[list(map(F,q))for q in data['relations']['g']]
    assert G==[[U[1],U[2],1],[U[2],1,0],[1,0,0]]
    # The g relation is the exact quotient of the monic U by Y-R,
    # and g was already lifted from a distinct simple root of U.
    def eval_rg(f):return ev([ev(list(map(F,q)),R)for q in f],g)
    A=[eval_rg(f)for f in data['relations']['a']]
    assert data['relations']['a'][-1]==[['1','0','0'],['0','0','0']]
    d=A[1]*A[1]-4*A[0]
    assert d.signature()==(0,1)
    sq=root([-modq(d.x,3**d.p),0,1],1,d.p)
    a=(-A[1]+sq)/2
    b=-A[1]-a
    assert a.signature() and b.signature() and (a-b).signature()
    defect=ev([eval_rg(f)for f in data['normalized_order11_bush_defect']],a)
    print("chosen Hensel images: R,g,h",R.signature(),g.signature(),h.signature())
    print("head discriminant and a,b",d.signature(),a.signature(),b.signature(),"precision",d.p)
    print("normalized order-eleven bush image",defect.signature(),"precision",defect.p)
    print("Q3 homomorphism from all three verified literal monic relations")
if __name__=="__main__":
    verify(json.loads(Path(sys.argv[1]).read_text()))
