"""Exact Q(a) Euclidean field and characteristic-zero resultant interpolation."""
from fractions import Fraction as F
from functools import lru_cache

D=(F(1),F(-27),F(225),F(-825),F(1485),F(-1287),F(429))
def trim(a):
    p=list(map(F,a))
    while p and not p[-1]: p.pop()
    return tuple(p)
def padd(a,b):
    return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b))))
def pscale(a,s):
    return trim(c*s for c in a) if s else ()
def psub(a,b): return padd(a,pscale(b,-1))
def pmul(a,b):
    if not a or not b: return ()
    if len(a)==1: return pscale(b,a[0])
    if len(b)==1: return pscale(a,b[0])
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return trim(out)
def pdivrem(a,b):
    assert b
    a=list(a); n=len(b)-1
    q=[F(0)]*max(0,len(a)-n)
    while len(a)>n:
        i=len(a)-n-1
        t=a[-1]/b[-1]
        q[i]=t
        for j in range(n):
            a[i+j]-=t*b[j]
        a.pop()
        while a and not a[-1]: a.pop()
    return trim(q),tuple(a)
def pexact(a,b):
    q,r=pdivrem(a,b)
    assert not r
    return q
def pat(a,t):
    k=F(0)
    for c in a[::-1]: k=k*t+c
    return k
def ppow(a,n):
    w=(F(1),)
    for _ in range(n): w=pmul(w,a)
    return w
def mon(s,i): return (F(0),)*i+(F(s),)
def reduce_a(c):
    # For usual field products, keep the reduction small and direct.
    if len(c)<=6: return c
    z=list(c)
    for j in range(len(z)-1,5,-1):
        if z[j]:
            lead=z[j]/D[-1]
            for i in range(6): z[j-6+i]-=lead*D[i]
    return trim(z[:6])
@lru_cache(maxsize=1024)
def inv_a(p):
    assert p
    if len(p)==1: return (1/p[0],)
    a,b=D,p
    s,t=(),(F(1),)
    while b:
        q,r=pdivrem(a,b)
        a,b=b,r
        s,t=t,psub(s,pmul(q,t))
    assert len(a)==1
    return reduce_a(pscale(s,1/a[0]))

class K:
    def __init__(self,v=0):
        self.p=reduce_a(trim(v)) if isinstance(v,(list,tuple)) else trim([v])
    def __bool__(self): return bool(self.p)
    def __add__(self,o):
        o=o if isinstance(o,K) else K(o)
        return K(padd(self.p,o.p))
    __radd__=__add__
    def __neg__(self): return K(pscale(self.p,-1))
    def __sub__(self,o): return self+-o
    def __rsub__(self,o): return (-self)+o
    def __mul__(self,o):
        o=o if isinstance(o,K) else K(o)
        return K(pmul(self.p,o.p))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=o if isinstance(o,K) else K(o)
        return K(pmul(self.p,inv_a(o.p)))
    def __pow__(self,n):
        if n<0: return (K(1)/self)**(-n)
        r=K(1); a=self
        while n:
            if n%2: r=r*a
            n//=2
            if n: a=a*a
        return r

def ktrim(A):
    A=list(A)
    while A and not A[-1]: A.pop()
    return A
def kadd(A,B):
    return ktrim((A[i] if i<len(A) else K())+(B[i] if i<len(B) else K())
                 for i in range(max(len(A),len(B))))
def kdivrem(A,B):
    A=list(A); n=len(B)-1
    q=[K()] * max(0,len(A)-n)
    if not A or len(A)<=n: return q, A
    inverse=K(1)/B[-1]
    while len(A)>n:
        k=len(A)-n-1
        c=A[-1]*inverse
        q[k]=c
        for j in range(n): A[k+j]=A[k+j]-c*B[j]
        A.pop()
        while A and not A[-1]: A.pop()
    return ktrim(q),A
def kres(A,B):
    out=K(1)
    while True:
        if not A or not B: return K()
        m,n=len(A)-1,len(B)-1
        if n==0:return out*(B[0]**m)
        _,r=kdivrem(A,B)
        if not r:return K()
        out=out*(B[-1]**(m-len(r)+1))
        if m*n%2: out=-out
        A,B=B,r
def fixed_res(A,B):
    A,B=ktrim(A),ktrim(B)
    if not A or not B:return K()
    m,n=len(A)-1,len(B)-1
    if m<5 and n<5:return K()
    r=kres(A,B)
    if m<5:
        r=r*B[-1]**(5-m)
        if (5-m)*5%2:r=-r
    if n<5:r=r*A[-1]**(5-n)
    return r

def coefficients():
    X=(F(0),F(1))
    q=trim([1,-4,1]); H=trim([-1,4,-6,5]); A=trim([-5,6,-4,1])
    G=trim([1,-3,1]); d=trim([5,-14,5]); plus=trim([1,1])
    hp=pmul(pmul(q,mon(1,4)),pmul(ppow(plus,3),pmul(G,d)))
    b1=[pexact(padd(pmul(H,ppow(X,i)),pmul(mon(1,4),A)),trim([-1,1]))
          for i in range(6)]
    b2=[pexact(psub(pmul(pmul(H,ppow(trim([0,-1,-1]),i)),ppow(q,5-i)),hp),
                trim([1,-3,2])) for i in range(6)]
    strict=pmul(pmul(mon(1,21),ppow(plus,3)),
              pmul(ppow(trim([-2,1]),5),pmul(ppow(trim([-1,1]),7),ppow(H,5))))
    return b1,b2,strict

def interpolate(B1,B2,bound=110):
    fi=[K(D[i+1:]) for i in range(6)]
    vals=[fixed_res([fi[i]*pat(B1[i],x) for i in range(6)],
                    [fi[i]*pat(B2[i],x) for i in range(6)]) for x in range(bound+1)]
    # Newton interpolation at 0,...,bound using successive exact differences.
    poly=[]; basis=(F(1),); n=0
    while vals:
        poly=kadd(poly,[vals[0]*b for b in basis])
        vals=[v-u for u,v in zip(vals,vals[1:])]
        n+=1
        if vals:basis=pscale(pmul(basis,trim([1-n,1])),F(1,n))
    return [trim(p.p[i] if i<len(p.p) else 0 for p in poly) for i in range(6)]
