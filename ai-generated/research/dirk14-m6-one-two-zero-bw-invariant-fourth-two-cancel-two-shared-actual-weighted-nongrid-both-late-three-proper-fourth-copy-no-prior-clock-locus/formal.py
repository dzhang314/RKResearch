
from flint import fmpq_mpoly_ctx
from itertools import permutations,combinations
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
C=fmpq_mpoly_ctx.get(("a","b","x","u"))
ar,br,xr,ur=C.gens()
class Rat:
    __slots__=('n','d')
    def __init__(self, n=0,d=1):
        if isinstance(n,Rat):
            assert d==1; self.n,self.d=n.n,n.d; return
        n,d=(C.constant(x) if isinstance(x,int) else x for x in (n,d))
        assert d
        if not n:
            self.n,self.d=C.constant(0),C.constant(1);return
        g=n.gcd(d)
        n,d=n//g,d//g
        a=d.leading_coefficient()
        self.n,self.d=n/a,d/a
    def __neg__(self):return Rat(-self.n,self.d)
    def __add__(self,b):
        b=Rat(b)
        return Rat(self.n*b.d+self.d*b.n,self.d*b.d)
    __radd__=__add__
    def __sub__(self,b):return self+-Rat(b)
    def __rsub__(self,b):return Rat(b)+-self
    def __mul__(self,b):
        b=Rat(b);return Rat(self.n*b.n,self.d*b.d)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=Rat(b);return Rat(self.n*b.d,self.d*b.n)
    def __rtruediv__(self,b):return Rat(b)/self
    def __pow__(self,k):return Rat(self.n**k,self.d**k)
    def __eq__(self,b):
        b=Rat(b);return self.n==b.n and self.d==b.d
    def __bool__(self):return bool(self.n)
def poly_hull(nodes):
    a=[Rat(0),Rat(1)]
    for t in nodes:
        b=[Rat(0)]*(len(a)+1)
        for i,w in enumerate(a):
            b[i]-=w*t;b[i+1]+=w
        a=b
    return a
def av(a,x,k=0):
    return sum(w*x**(i+k+1)/(i+k+1) for i,w in enumerate(a))
def row(ts,rhs):
    out=[]
    for t in ts:
        q=poly_hull(tuple(r for r in ts if r!=t))
        out.append(sum(w*v for w,v in zip(q[1:],rhs))/prod(t-r for r in ts if r!=t)/t)
    return tuple(out)
def fit(ts,vs,x):
    return sum(w*prod((x-r)/(t-r) for r in ts if r!=t) for t,w in zip(ts,vs))

P=Rat(1);Q,R,S,U=map(Rat,(ar,br,xr,ur));ch=(P,Q,R)
e=P**3/6
m=row(ch+(S,),(S**2/2,S**3/3,S**4/4,S**5/5))
piv=(R-S)*m[2]
V=-(e*(P-S)*m[0]+U*(Q-S)*m[1])/piv
T=(Q**3/6-U)/(P*(Q-P));delta=Q/2-P*T/Q
L=lambda r:fit((P,Q),(U*(3*P/2),U*(P+Q)+Q**3*(Q-2*P)/12),r)
H=lambda r:fit((P,Q),(U*P/2,U*delta+T*e),r)
Y=row(ch,(U*R**2/2,U*(R**3/3+V),U*R**4/4+V*L(R)))
Kbar=fit(ch,(U*V*(P**2/2),V*(U*delta*Q+T*e*P),sum(y*d*t for y,d,t in zip(Y,(e,U,V),ch))),S)
B5=fit(ch,(U*V*(9*P**2/5),V*(T*P**4+delta*Q**4-Q**5/5),sum(y*t**4 for y,t in zip(Y,ch))-U*R**5/5),S)
g=row(ch+(S,),(Rat(0),U*V,V*L(S),B5))
F=sum(y*d for y,d in zip(Y,(e,U,V)))-V*H(R)
G=sum(a*d*(t-S) for a,d,t in zip(g,(e,U,V),ch))-(Kbar-S*V*H(S))
assert F.d.degrees()[3]==G.d.degrees()[3]==0

a,b,s=ar,br,xr
def coeff(x):
    d=x.to_dict()
    return tuple(C.from_dict({(i,j,k,0):v for (i,j,k,t),v in d.items() if t==r}) for r in (3,2,1,0))
if not direct:
    x=F.n.resultant(G.n,3)
else:
    rows=[(C.constant(0),)*i+coeff(w)+(C.constant(0),)*(2-i) for w in (F.n,G.n) for i in range(3)]
    t=[C.constant(1)]+[C.constant(0)]*63
    for m in range(1,64):
        ix=[i for i in range(6) if m>>i&1];r=len(ix)-1
        t[m]=sum((-1)**(r-j)*rows[r][i]*t[m^(1<<i)] for j,i in enumerate(ix))
    x=t[-1]
assert F.n.degrees()[3]==G.n.degrees()[3]==3
pi=lambda u,v:-3*s*s+5*(u+v)*s-10*u*v
chi=2*s**3-3*(1+a+b)*s*s+5*(a+b+a*b)*s-10*a*b
g=a**11*b**8*(a-1)**9*(b-1)**3*(a-b)**3*s**6*(s-1)**3*(a-s)**3*(b-s)**3
g=g*pi(1,a)**4*pi(1,b)*pi(a,b)*chi
k,r=divmod(x,g)
assert r.is_zero() and set(k.to_dict())=={(0,0,0,0)} and k.leading_coefficient()
print("Exact moving clock resultant: guarded factors, two quadratics and one cubic, with independent determinant read.")

