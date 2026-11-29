"""Exact tower Q(sqrt(15), sqrt(495−66sqrt(15)), sqrt(495+66sqrt(15)))."""
from fractions import Fraction as Q
from math import lcm

def table():
    out=[]
    for u in range(8):
        row=[]
        for v in range(8):
            d={}
            s=u&v
            for i,p in ([(0,495),(1,-66)] if s&2 else [(0,1)]):
                for j,q in ([(0,495),(1,66)] if s&4 else [(0,1)]):
                    k=(u&1)+(v&1)+i+j
                    idx=((u^v)&6)|(k%2)
                    d[idx]=d.get(idx,0)+p*q*15**(k//2)
            row.append(tuple((i,k) for i,k in sorted(d.items()) if k))
        out.append(tuple(row))
    return tuple(out)

T=table()
Z=(Q(0),)*8
def mul8(x,y):
    z=[Q(0)]*8
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                if b:
                    p=a*b
                    for k,c in T[i][j]:
                        z[k]+=c*p
    return tuple(z)
def sc(x,a):return tuple(a*u for u in x)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def inv_raw(x,n=3):
    if not n:return (1/x[0],)+Z[1:]
    q=1<<(n-1);a=x[:q]+Z[q:];b=x[q:2*q]+Z[q:]
    if not any(b):return inv_raw(a,n-1)
    rel={1:(15,0),2:(495,-66),3:(495,66)}[n]+Z[2:]
    div=inv_raw(sub(mul8(a,a),mul8(rel,mul8(b,b))),n-1)
    return mul8(a,div)[:q]+sc(mul8(b,div)[:q],-1)+Z[2*q:]
class K:
    __slots__=('v',)
    def __init__(self,n=0,d=1):
        if isinstance(n,K):self.v=n.v
        elif isinstance(n,(list,tuple)):
            assert len(n)<=8
            self.v=tuple(map(Q,n))+Z[len(n):]
        else:self.v=(Q(n)/d,)+Z[1:]
    @staticmethod
    def raw(x):
        a=object.__new__(K);a.v=x;return a
    def __add__(a,b):return K.raw(add(a.v,K(b).v))
    __radd__=__add__
    def __sub__(a,b):return K.raw(sub(a.v,K(b).v))
    def __rsub__(a,b):return K.raw(sub(K(b).v,a.v))
    def __neg__(a):return K.raw(sc(a.v,-1))
    def __mul__(a,b):
        b=K(b)
        if not any(b.v[1:]):return K.raw(sc(a.v,b.v[0]))
        if not any(a.v[1:]):return K.raw(sc(b.v,a.v[0]))
        return K.raw(mul8(a.v,b.v))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=K(b)
        if not any(b.v[1:]):return K.raw(sc(a.v,1/b.v[0]))
        return a*K.raw(inv_raw(b.v))
    def __rtruediv__(a,b):return K(b)/a
    def __pow__(a,n):
        if n<0:return K(1)/(a**(-n))
        z=K(1)
        while n:
            if n&1:z=z*a
            n>>=1
            if n:a=a*a
        return z
    def __eq__(a,b):return a.v==K(b).v
    def __bool__(a):return any(a.v)
    def strs(a):return list(map(str,a.v))
    def __repr__(a):return str(a.strs())
    def __hash__(a):return hash(a.v)
    def eval(a,Q0):
        c=Q0(15)**Q0(1,2);u=(Q0(495)-66*c)**Q0(1,2);v=(Q0(495)+66*c)**Q0(1,2)
        return sum((Q0(x.numerator,x.denominator)*c**(i&1)*u**bool(i&2)*v**bool(i&4) for i,x in enumerate(a.v)),Q0(0))
def basis(i):return K([0]*i+[1])
def integerize(A):
    d=lcm(*(x.denominator for a in A for x in a.v))
    return d,[[int(d*x)for x in a.v]for a in A]
G,H,J=map(basis,(1,2,4))
assert G*G==15 and H*H==495-66*G and J*J==495+66*G
