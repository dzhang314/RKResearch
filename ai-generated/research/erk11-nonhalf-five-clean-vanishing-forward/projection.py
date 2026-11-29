from math import prod
from flint import fmpq_poly as P, fmpq as F
assert __debug__
class R:
    __slots__=('p','q')
    def __init__(self,n=0,d=1):
        if isinstance(n,R): self.p,self.q=n.p,n.q;return
        n=n if isinstance(n,P) else P([n]);d=d if isinstance(d,P) else P([d])
        assert d
        g=n.gcd(d);n,d=n//g,d//g
        k=d.leading_coefficient()
        self.p,self.q=n/k,d/k
    def __bool__(self):return bool(self.p)
    def __eq__(self,b):
        if isinstance(b,A):return NotImplemented
        b=R(b);return self.p==b.p and self.q==b.q
    def __neg__(self):return R(-self.p,self.q)
    def __add__(self,b):
        if isinstance(b,A):return NotImplemented
        b=R(b);return R(self.p*b.q+self.q*b.p,self.q*b.q)
    __radd__=__add__
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,A):return NotImplemented
        b=R(b);return R(self.p*b.p,self.q*b.q)
    __rmul__=__mul__
    def __truediv__(self,b):
        if isinstance(b,A):return NotImplemented
        b=R(b);return R(self.p*b.q,self.q*b.p)
    def __rtruediv__(self,b):return R(b)/self
    def __pow__(self,k):return R(self.p**k,self.q**k)
    def __repr__(self):return repr(self.p)+' / '+repr(self.q)

class A:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        if isinstance(a,A): self.a,self.b=a.a,a.b;return
        self.a,self.b=R(a),R(b)
    def __bool__(self):return bool(self.a) or bool(self.b)
    def __add__(self,v):
        v=A(v);return A(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return A(-self.a,-self.b)
    def __sub__(self,v):return self+-v
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        v=A(v)
        return A(self.a*v.a-self.b*v.b*tau,self.a*v.b+self.b*v.a+self.b*v.b*sigma)
    __rmul__=__mul__
    def conj(self):return A(self.a+sigma*self.b,-self.b)
    def norm(self):return self.a*self.a+sigma*self.a*self.b+tau*self.b*self.b
    def __truediv__(self,v):
        v=A(v);w=self*v.conj();n=v.norm()
        return A(w.a/n,w.b/n)
    def __rtruediv__(self,v):return A(v)/self
    def __pow__(self,k):return prod((self for _ in range(k)),start=A(1))
    def __repr__(self):return repr(self.a)+' + v * '+repr(self.b)

Z=R(0);O=R(1)
def trim(f):
    f=list(f)
    while f and not f[-1]:f.pop()
    return f
def plus(a,b):
    return trim([(a[i] if i<len(a) else Z)+(b[i] if i<len(b) else Z)
                 for i in range(max(len(a),len(b)))])
def minus(a,b):return plus(a,[-x for x in b])
def mul(a,b):
    if not (a and b):return []
    q=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):q[i+j]=q[i+j]+x*y
    return trim(q)
def divmodx(f,g):
    assert g
    f=list(f);a=[Z]*max(0,(len(f)-len(g)+1))
    while len(f)>=len(g):
        k=len(f)-len(g);p=f[-1]/g[-1]
        f=minus(f,[Z]*k+[p*x for x in g]);a[k]=p
    return trim(a),f
def mod(a,b):return divmodx(a,b)[1]
def inv(a,b):
    x,y=a,b
    u,v=[O],[]
    while y:
        q,r=divmodx(x,y)
        x,y=y,r
        u,v=v,minus(u,mul(q,v))
    assert len(x)==1
    d=x[0]
    ans=mod([c/d for c in u],b)
    assert mod(mul(a,ans),b)==[O]
    return ans
def integrate(a,shift=0):
    return sum((c/(i+1+shift) for i,c in enumerate(a)),Z)
def evalx(a,x):
    z=0
    for c in reversed(a):z=z*x+c
    return z
def lin(a):return [-a,O]
def fac(p):
    return [(v.degree(),m,list(v) if v.degree()<=6 else '') for v,m in p.factor()[1]]

k=R(P([0,1]))
r=(k+150/k-20)/6;y=4-k/10-25/k
assert 15*y*y+(24*r-40)*y+9*r*r-36*r+30==0
assert 15*(r+y)-10==k
th=1-y;s=F(3,4)*r
Q=[F(3,10)*r*r,-F(6,5)*r,O]
B=[O]
for h in (Z,O,th,r,s):B=mul(B,lin(h))
QB=mul(Q,B)
m=[integrate(QB,i) for i in range(4)]
d=m[0]*m[2]-m[1]**2
S=m[0]*m[3]-m[1]*m[2]
T=m[1]*m[3]-m[2]**2
sing=d.p.gcd(S.p).gcd(T.p)
assert sing==1
print('Exact hull-pivot gcd 1 (numerator degrees 20, 20, 20).',flush=True)
for nm,ob in (('d',d),('S',S),('T',T)):
 assert ob.p.degree()==20 and ob.q.degree()==10
sigma=S/d;tau=T/d
H=mul(B,[tau,-sigma,O])
F9=mul(Q,H)
K=[sum((F9[k]/(k-j) for k in range(j+1,10)),Z) for j in range(9)]

iv=inv(K,F9)

v=A(0,1)
def I(j,x):
    return sum((Q[i]*x**(i+j+1)/(i+j+1) for i in range(3)),0)
def J(j,x):return I(j,O)-I(j,x)
gth=J(0,th)-J(2,th)
gv=(th+1)*J(1,v)-th*J(0,v)-J(2,v)
AA=evalx(K,th)*gth/(1-th)
BB=(evalx(K,v)*gv/(1-v)-AA)/(v-th)
P0=[O,-O];P1=mul(P0,lin(th))
def gram(a,b):
    H=mod(mul(mul(a,b),iv),F9)
    return H[8] if len(H)==9 else Z
G0,G1,G2=gram(P0,P0),gram(P0,P1),gram(P1,P1)
ng=AA*AA*G0+2*AA*BB*G1+BB*BB*G2
bo=K[0]/F9[1]
go=(AA-BB*th)/K[0]
e=(1-36*bo)*ng-bo*go*go
N=e.norm()
assert (N.p.degree(),N.q.degree())==(276,264)
assert fac(N.p)==[(276,1,'')]
print('Exact Gram-determinant norm: irreducible numerator degree 276, denominator degree 264.',flush=True)
