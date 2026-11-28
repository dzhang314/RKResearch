#!/usr/bin/env python3
"""2-adic ball split replay for actual outer cubics and inner/head parameters."""
from fractions import Fraction as F
from pathlib import Path
from itertools import permutations
from functools import reduce
from math import gcd
from importlib.util import spec_from_file_location,module_from_spec
import sys

spec=spec_from_file_location("projective_cubic",Path(__file__).with_name("local-cubic.py"))
C=module_from_spec(spec);spec.loader.exec_module(C)
INF=10_000
def v2int(n):return (n&-n).bit_length()-1 if n else INF
def val(x):return v2int(x.numerator)-v2int(x.denominator) if x else INF
def unit(x,mod=8):
    x=x/(F(2)**val(x))
    return x.numerator*pow(x.denominator,-1,mod)%mod

class Ball:
    def __init__(self,m,p=INF):
        self.m=F(m);self.p=min(p,INF)
        if self.p<INF and self.m:
            v=val(self.m)
            if self.p<=v:
                self.m=F(0)
            else:
                self.m=unit(self.m,2**(self.p-v))*F(2)**v
    @staticmethod
    def C(x):return x if isinstance(x,Ball) else Ball(x)
    def __add__(self,b):
        b=Ball.C(b);return Ball(self.m+b.m,min(self.p,b.p))
    __radd__=__add__
    def __neg__(self):return Ball(-self.m,self.p)
    def __sub__(self,b):return self+(-Ball.C(b))
    def __rsub__(self,b):return Ball.C(b)+(-self)
    def __mul__(self,b):
        b=Ball.C(b)
        return Ball(self.m*b.m,min(INF,val(self.m)+b.p,val(b.m)+self.p,self.p+b.p))
    __rmul__=__mul__
    def inverse(self):
        v=val(self.m)
        if self.p<=v:raise ArithmeticError("uncertain inverse")
        return Ball(1/self.m,min(INF,self.p-2*v))
    def __truediv__(self,b):return self*Ball.C(b).inverse()
    def __rtruediv__(self,b):return Ball.C(b)*self.inverse()
    def __pow__(self,k):
        if not k:return Ball(1)
        if k<0:return self.inverse()**(-k)
        return self*(self**(k-1))
    def finite(self):return val(self.m)<self.p
    def vt(self):
        return (val(self.m),unit(self.m)) if val(self.m)+2<self.p else None

def lift(a,root,n=50):
    p=2; m=p
    Q=[j*x for j,x in enumerate(a)if j]
    assert ev(a,root)%p==0 and ev(Q,root)%p!=0
    for _ in range(1,n):
        root+=m*((-ev(a,root)//m)%p)
        m*=p
        assert ev(a,root)%m==0
    return Ball(root,n)

def roots(poly,n=50):
    assert C.projective(poly,2) is True
    G,_=C.norm(poly,2); groups,inf,_=C.groups(G,2)
    out=[]
    def go(H,ri,m,pos,depth,reverse,path):
        J,_=C.norm(H,2)
        if m==1:
            z=pos+2**depth*lift(J,ri,n)
            if reverse:z=z.inverse()
            out.append((z,path+(ri,)))
        else:
            K=C.shift(J,ri,2)
            R,_=C.norm(K,2);rr,_,_=C.groups(R,2)
            assert sum(nn for _,nn in rr)==m
            for x,nn in rr:
                go(K,x,nn,pos+2**depth*ri,depth+1,reverse,path+(ri,))
    for x,m in groups:go(G,x,m,0,0,False,())
    if inf:go(G[::-1],0,inf,0,0,True,("inf",))
    assert len(out)==3
    return out

def add(a,b):return [(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))]
def scale(a,x):return [v*x for v in a]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def hull(*z):
    c=[1]
    for x in z:c=mul(c,[-x,1])
    return c
def I(p,k=0):return sum(F(1,i+k+1)*a for i,a in enumerate(p))
def ev(p,x):
    a=0
    for z in p[::-1]:a=a*x+z
    return a
def half_chart(c,f,g,h,r):
    B=hull(0,1,c)
    T=hull(f,g,h)
    V=[75*c**3-108*c*c+45*c-5,-3*(175*c**3-244*c*c+97*c-10),
       3*(350*c**3-476*c*c+183*c-18),-15*(42*c**3-56*c*c+21*c-2)]
    om=210*c**3-336*c*c+168*c-28
    k=I(mul(mul(mul(B,T),hull(r)),hull(c)))
    beta=V[0]/T[0]
    Phi=mul(hull(1,c),add(V,scale(T,-beta)))
    P0=[0,-c,1]
    P1=[1,om]
    def rows(P,κ):
        W=mul(mul(B,T),P)
        e0,e1=I(W),I(W,1)
        x=e0*r*c*c-2*κ*c
        y=e0*(-r*c-c*c)+e1*c+κ*(c+2)
        z=-r*c*c*e1+κ*c*c
        V0=mul(Phi,P)
        return (x,y,z,-I(V0,1),I(V0),I(V0,2))
    U0,U1=rows(P0,0),rows(P1,k)
    return V,T,om,U0,U1

def test(d,c,f,g,h,r,tmp):
    V,T,om,U0,U1=tmp
    piv=1+om*d
    if not piv:return None
    e=(c-d)/piv # e=(c-d)/(1+omega*d)
    t=d*e
    x,y,z,p,q,s=[a+t*b for a,b in zip(U0,U1)]
    D=x*q-y*p
    try:
        S0=(y*s-z*q)/D
        P0=(z*p-x*s)/D
    except ArithmeticError:return None
    H=S0*S0-4*P0
    v=H.vt()
    if not v or v[0]%2 or v[1]!=1:return None
    points=[Ball(a) for a in (0,1,c,d,e,f)]+[g,h,r]
    if any(not (a-b).finite()for i,a in enumerate(points)for b in points[:i]):return None
    if any(not (a*a-S0*a+P0).finite()for a in points+[Ball(c/2)]):return None
    return e,D,H,S0,P0


if __name__=="__main__":
    data=Path(sys.argv[2]).read_text().splitlines()
    cand=[(F(row.split()[0]),F(row.split()[1]),list(map(int,row.split()[2:]))) for row in data]
    D=sorted({F(a,b)for a in range(-20,21)for b in range(1,17)if a},key=lambda x:(abs(x.numerator)+x.denominator,x))
    for c,f,U in cand:
        rlist=roots(U,n=60)
        rs=[r for r,tag in rlist]
        print("outer",c,f,[(r.vt(),tag)for r,tag in rlist],flush=True)
        for i,r in enumerate(rs):
            g,h=[x for j,x in enumerate(rs)if j!=i]
            try:q=half_chart(c,f,g,h,r)
            except ArithmeticError: continue
            for d in D:
                out=test(d,c,f,g,h,r,q)
                if out:
                    e,de,H,s,p=out
                    print("CERTIFIED Q2 BOTH SPLITS",c,f,"R role",i,"d,e",d,e,
                         "head pivot",de.vt(),"discriminant",H.vt(),"precision",H.p,flush=True)
                    raise SystemExit
        print("no response in finite d grid",flush=True)
