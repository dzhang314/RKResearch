from math import prod
import sys
assert __debug__
from flint import fmpq_mpoly_ctx,fmpq as F
PC=fmpq_mpoly_ctx.get(("r","s"))
r0,s0=PC.gens()
def poly(a):return PC.from_dict({(0,0):a})
class R:
    __slots__=('p','q')
    def __init__(self,n=0,d=1):
        if isinstance(n,R): self.p,self.q=n.p,n.q;return
        n=n if hasattr(n,'to_dict') else poly(n);d=d if hasattr(d,'to_dict') else poly(d)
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
def fac(p):return [(v.degrees(),m) for v,m in p.factor()[1]]


r,s=R(r0),R(s0)
th=r-F(1,2)
Q=[-F(2,3)*r,O]
B=[O]
for h in (Z,O,th,r,s):B=mul(B,lin(h))
QB=mul(Q,B)
m=[integrate(QB,i) for i in range(4)]
D=m[0]*m[2]-m[1]**2
S=m[0]*m[3]-m[1]*m[2]
T=m[1]*m[3]-m[2]**2
sigma=S/D;tau=T/D
F8=mul(QB,[tau,-sigma,O])
K=[sum((F8[k]/(k-j) for k in range(j+1,9)),Z) for j in range(8)]
eta=integrate(F8,2)
assert integrate(F8)==0 and integrate(F8,1)==0
print('basic bivar hull solved; eta degrees',eta.p.degrees(), eta.q.degrees(),flush=True)
iv=inv(K,F8)
print('Exact finite-hull inverse verified.',flush=True)
v=A(0,1)
def I(j,x):
    return sum((Q[i]*x**(i+j+1)/(i+j+1) for i in range(2)),0)
def J(j,x):return I(j,O)-I(j,x)
gth=J(0,th)-J(2,th)
gv=(th+1)*J(1,v)-th*J(0,v)-J(2,v)
G_A=evalx(K,th)*gth/(1-th)
G_B=(evalx(K,v)*gv/(1-v)-G_A)/(v-th)
Rg=(G_A-th*G_B,(1+th)*G_B-G_A,-G_B)
F_A=evalx(K,r)*(-I(2,r))/r
F_B=(evalx(K,s)*(r*I(1,s)-I(2,s))/s-F_A)/(s-r)
Rf=(Z,F_A-r*F_B,F_B)
mom=[]
for j in range(5):
    H=mod([Z]*j+iv,F8)
    mom.append((H[7] if len(H)==8 else Z)+(1/eta if j==4 else Z))
def Gram(a,b):
    return sum(a[i]*b[j]*mom[i+j] for i in range(3) for j in range(3))
FF=Gram(Rf,Rf)
assert FF.p.degrees()==(34,12) and FF.q.degrees()==(30,12)
assert fac(FF.p)==[((34,12),1)]
print("Forward square: irreducible numerator bidegree (34,12).",flush=True)
FG=Gram(Rf,Rg).norm()
assert FG.p.degrees()==(38,12) and FG.q.degrees()==(30,12)
assert fac(FG.p)==[((38,12),1)]
print("Chronological mixed norm: irreducible numerator bidegree (38,12).",flush=True)
from flint import fmpq_poly as UP
def one(p,v):
    d=p.to_dict();assert all(k[1-v]==0 for k in d)
    return UP([d.get((i,0) if v==0 else (0,i),0)
               for i in range(p.degrees()[v]+1)])
if "--project" in sys.argv:
    E=one(FF.p.resultant(FG.p,1),0)
    assert E.degree()==828
    ff=E.factor()[1]
    assert sorted((f.degree(),m) for f,m in ff)==[
        (1,18),(1,36),(8,6),(8,18),(21,2),(30,2),(480,1)]
    assert E%UP([0,1])**36==0
    assert E%UP([-3,4])**18==0
    print("Padded r projection degree 828: factor degrees "
          "1,1,8,8,21,30,480; multiplicities (36,18,6,18,2,2,1).")
    print("Only r=0 is removed here. The other factors require actual real fibre checks.")
