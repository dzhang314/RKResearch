"""Exact elimination of the κ=0 physical adjacent-pair branch over Q(d)."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-onset-six-early-endpoint-twin'))
from degree7 import *
from itertools import permutations

U=A(1);Z0=A(0)
def det(M):
    n=len(M)
    return sum((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))
               *prod((M[i][p[i]]for i in range(n)),start=U)
               for p in permutations(range(n)))
Target=[[L(mul(T(i),[Z0]*j+Z))for j in range(3)]for i in range(4)]
D=[det([row+[A(int(i==j))]for i,row in enumerate(Target)])for j in range(4)]
assert len(poly(D))==4
D=xy(D,1/D[-1])

def pdiv0(a,b):
    a=poly(a);b=poly(b);assert b
    q=[Z0]*max(0,len(a)+1-len(b))
    for j in reversed(range(len(q))):
        q[j]=a[j+len(b)-1]/b[-1]
        for i,c in enumerate(b):a[i+j]-=q[j]*c
    return poly(q),poly(a)

class B:
    __slots__=('v',)
    def __init__(self,v=0):
        if isinstance(v,B):self.v=v.v
        elif isinstance(v,list):self.v=pdiv0(list(map(A,v)),D)[1]
        else:self.v=[A(v)]if A(v)else []
    def __bool__(x):return bool(x.v)
    def __repr__(x):return repr(x.v)
    def __add__(x,y):return B(add(x.v,B(y).v))
    __radd__=__add__
    def __neg__(x):return B(xy(x.v,-1))
    def __sub__(x,y):return x+-B(y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        y=B(y)
        return B(mul(x.v,y.v))if x and y else B()
    __rmul__=__mul__
    def inv(x):
        a,b=D,x.v; f,g=[],[U]
        while b:
            q,r=pdiv0(a,b);a,b=b,r
            f,g=g,add(f,xy(mul(q,g),-1))if q and g else f
        assert len(a)==1 and a[0],('non-unit in the singular v quotient',x,gcd(x.v,D))
        return B(xy(f,1/a[0]))
    def __truediv__(x,y):return x*B(y).inv()
    def __rtruediv__(x,y):return B(y)*x.inv()
    def __pow__(x,k):
        z=B(1)
        for j in range(k):z*=x
        return z

def shallow(M,rhs):
    row=[list(map(B,u))+[B(r)]for u,r in zip(M,rhs,strict=True)]
    for j in range(len(M)):
        k=next(i for i in range(j,len(M))if row[i][j])
        row[j],row[k]=row[k],row[j]
        x=row[j][j].inv()
        row[j]=[b*x for b in row[j]]
        for i in range(j+1,len(row)):
            x=row[i][j]
            row[i]=[a-x*b for a,b in zip(row[i],row[j],strict=True)]
    q=[B(0)]*len(M)
    for j in reversed(range(len(M))):q[j]=row[j][-1]-dot(row[j][j+1:-1],q[j+1:])
    return q

v=B([Z0,U]);vj=[v**i for i in range(4)]
P,S,c=shallow([[B(w[0]),-B(w[1]),-z]for w,z in zip(Target[:3],vj[:3],strict=True)],[-B(w[2])for w in Target[:3]])
assert all(not(B(w[2])-S*B(w[1])+P*B(w[0])-c*z)for w,z in zip(Target,vj,strict=True))
At=shallow(M,vj)
B0,B1=[[B(a)for a in Q3[j]]for j in range(2)]

# Work in the quadratic with s+r=S, sr=P.  No s or r pivot is used.
def con(x):return (B(x),B(0))
def ad(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]
def su(x,y):return ad(x,neg(y))
def mu(x,y):
    u,v=x;w,t=y
    return u*w-v*t*P,u*t+v*w+v*t*S
def pv(f,x):
    v=con(0)
    for q in reversed(f):v=ad(mu(x,v),con(q))
    return v
s=(B(0),B(1));r=(S,B(-1))
fr=su(pv(B1,r),mu(s,pv(B0,r)));fs=su(pv(B1,s),mu(s,pv(B0,s)))
g=su(mu(fr,pv(At,s)),mu(fs,pv(At,r)))
a,b=g
N=a*a+a*b*S+b*b*P
N.inv()
print('All three κ=0 target determinants: cubic v, unit Cramer pivots, and unit exact second-clock norm.',flush=True)
