#!/usr/bin/env python3
"""Exact rational coefficient algebra for the prospective Q2 physical tableau."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd
from functools import reduce
import sys,json,sympy as S
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import replay as O
sys.path.insert(0,str(Path(sys.argv[2]).resolve()))
import spectrum as sp
import literal as lit

def trim(x):
    x=list(x)
    while x and not x[-1]:x.pop()
    return x
def pxadd(x,y,z=1):
    a=[0]*max(len(x),len(y))
    for i,u in enumerate(x):a[i]+=u
    for i,u in enumerate(y):a[i]+=z*u
    return trim(a)
def pxmul(x,y):
    a=[0]*max(0,len(x)+len(y)-1)
    for i,u in enumerate(x):
        for j,v in enumerate(y):a[i+j]+=u*v
    return trim(a)
def pxdiv(x,y):
    x=trim(x); y=trim(y)
    if not y:raise ZeroDivisionError("zero polynomial")
    q=[0]*max(0,len(x)-len(y)+1)
    while len(x)>=len(y):
        j=len(x)-len(y); z=x[-1]/y[-1]; q[j]=z
        for i,t in enumerate(y):x[i+j]-=z*t
        x=trim(x)
    return trim(q),x
class Ext:
    def __init__(self,base,relation,name):
        self.base=base
        self.rel=[base(z) for z in relation]
        self.name=name
        assert self.rel[-1]==1
        self.degree=len(self.rel)-1
    def __call__(self,x):
        if isinstance(x,E) and x.K is self:return x
        return E(self,[self.base(x)])
    def variable(self):return E(self,[self.base(0),self.base(1)])
class E:
    def __init__(self,K,x):
        self.K=K; self.x=tuple(trim(x))
    def wrap(self,x):
        try: return self.K(x)
        except TypeError: return NotImplemented
    def __bool__(self):return bool(self.x)
    def __eq__(self,b):
        b1=self.wrap(b)
        if b1 is NotImplemented:return b==self if isinstance(b,E) else NotImplemented
        return self.x==b1.x
    def __hash__(self):
        if not self.x:return hash(0)
        if len(self.x)==1:return hash(self.x[0])
        return hash(self.x)
    def __add__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return original+self if isinstance(original,E) else NotImplemented
        return E(self.K,pxadd(self.x,b.x))
    __radd__=__add__
    def __neg__(self):return E(self.K,[-z for z in self.x])
    def __sub__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return (-original)+self if isinstance(original,E) else NotImplemented
        return E(self.K,pxadd(self.x,b.x,-1))
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return original*self if isinstance(original,E) else NotImplemented
        K=self.K;x=pxmul(self.x,b.x)
        for j in range(len(x)-1,K.degree-1,-1):
            if x[j]:
                for i in range(K.degree):x[j-K.degree+i]-=K.rel[i]*x[j]
        return E(K,x[:K.degree])
    __rmul__=__mul__
    def inverse(self):
        if not self:raise ZeroDivisionError("zero")
        K=self.K; x=self.K.rel; y=list(self.x);a=[];b=[K.base(1)]
        while y:
            q,d=pxdiv(x,y)
            x,y=y,d
            a,b=b,pxadd(a,pxmul(q,b),-1)
        if len(x)!=1:raise ZeroDivisionError("nonunit in "+K.name)
        a=[z/x[0] for z in a]
        return E(K,pxdiv(a,K.rel)[1])
    def __truediv__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return original.inverse()*self if isinstance(original,E) else NotImplemented
        return self*b.inverse()
    def __rtruediv__(self,b):return self.inverse()*b
    def __pow__(self,k):
        if k<0:return self.inverse()**(-k)
        a=self.K(1);x=self
        while k:
            if k&1:a=a*x
            k//=2
            if k:x=x*x
        return a
    def __repr__(self):
        return "e[" + self.K.name + "; " + str(len(self.x)) + "]"

def exact_chart():
    c,f,d,e=map(F,("-2","-1/9","-1/2","-1/1130"))
    cs=[F(q.as_expr().subs({O.c:S.Rational(c),O.f:S.Rational(f)}))for q in O.mn]
    U=[x/cs[-1]for x in cs]
    K=Ext(F,U,"R");r=K.variable()
    assert sp.val(U,r)==0
    Tail=pxdiv(U,[-r,K(1)])[0]
    print("monic cubic over Q and remaining quadratic over Q[R] normalized",flush=True)
    T3=sp.mul([-f,F(1)],Tail)
    y=sp.nodes
    B=y((F(0),F(1),c))
    M=sp.mul([F(0),F(0),F(1)],y((c,c)))
    JM=sp.primitive(M)
    S0=sp.mul([F(1),F(-1)],U)
    I=sp.moment;v=sp.val
    assert not I(sp.mul(S0,JM))
    assert not I(sp.mul(sp.mul(S0,y((f,))),M))
    W=sp.mul(sp.mul(sp.mul(B,T3),y((r,))),y((c,)))
    k=I(W);D=sp.delta(c)
    om=(D-1)/c
    assert e==(c-d)/(1+om*d)
    assert k
    j=I(sp.mul(sp.mul(sp.mul(S0,y((f,))),[0,1]),sp.mul(y((c,)),[1,om])))
    assert j+(1-2/c)*k==0
    Pde=y((d,e));V=sp.cubic(c);beta=V[0]/T3[0]
    E0=I(sp.mul(sp.mul(B,T3),Pde));E1=I(sp.mul(sp.mul(B,T3),Pde),1)
    κ=d*e*k
    x=E0*r*c*c-2*κ*c
    y1=E0*(-r*c-c*c)+E1*c+(c+2)*κ
    z=-E1*r*c*c+κ*c*c
    Phi=sp.mul(sp.mul(y((F(1),c)),Pde),sp.add(V,sp.scale(T3,-beta)))
    l0,l1,l2=I(Phi),I(Phi,1),I(Phi,2)
    Δ=x*l0+y1*l1
    assert Δ
    ss=(y1*l2-z*l0)/Δ;pp=(-z*l1-x*l2)/Δ
    L=Ext(K,Tail,"g"); g=L.variable();h=-Tail[1]-g
    H=Ext(L,[pp,-ss,K(1)],"a"); a=H.variable();b=ss-a
    assert v(T3,g)==0 and v(T3,h)==0
    st=sp.head(c,d,g,r,a,b,(e,f,h,M,JM),origin=True)
    print("actual cardinal, first four head ratios and fifth transition exact",flush=True)
    nl=sp.nonlinear(st)
    print("all actual nonlinear score and cofactor pairings exact",flush=True)
    A,w,x=lit.full(st,nl)
    print("exact strict Fin15 physical tableau, all eight-word rows and all retained/host guards checked",flush=True)
    assert len(A)==15 and len(w)==15
    assert all(len(row)==15 and all(not row[j] for j in range(i,15)) for i,row in enumerate(A))
    bush=sum(wi*xi**10 for wi,xi in zip(w,x))*11-1
    assert bush and bush*bush.inverse()==1
    print("actual scaled order-11 bush discrepancy is a unit in the coefficient algebra",flush=True)
    def ser(K,z):
        if K is F:return str(F(z))
        z=K(z)
        return [ser(K.base,z.x[i] if i<len(z.x) else 0)for i in range(K.degree)]
    if "--emit" in sys.argv:
        out=sys.argv[sys.argv.index("--emit")+1]
        result=dict(schema="ascending tower R/g/a coordinates", relations={v.name:[ser(v.base,z)for z in v.rel]for v in (K,L,H)},
                    A=[[ser(H,z)for z in row]for row in A], b=[ser(H,z)for z in w], clocks=[ser(H,z)for z in x],
                    normalized_order11_bush_defect=ser(H,bush))
        Path(out).write_text(json.dumps(result,separators=(",",":"))+"\n")
    if "--tree" in sys.argv:
        err,n=lit.rooted(A,x,w,10)
        assert err is None and sum(n.values())==1205
        print("all 1205 rooted conditions checked exactly",flush=True)

if __name__=="__main__":exact_chart()
