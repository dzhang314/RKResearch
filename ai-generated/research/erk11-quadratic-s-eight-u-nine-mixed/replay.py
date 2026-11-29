"""Exact adjusted-adjoint models; Python FLINT 0.9.0."""
from math import prod
import sys
assert __debug__
from flint import fmpq_mpoly_ctx,fmpq as F
PC=fmpq_mpoly_ctx.get(("r","y"))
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


from flint import fmpq_poly as UP

def build(early):
    global sigma,tau
    Y=[O,-O]
    Y2=mul(Y,Y)
    if early:
        r=y=R(F(3,4))
        t=R(r0)
        Q=plus(plus([2*(t-2)*a for a in Y2],[3*y*a for a in Y]),[-t*y*y])
    else:
        r,y=R(r0),R(s0)
        a=6*r*r-16*r+12
        E=a-6*y*y
        N=2*a+6*y*(2*r-3)
        t=N/E
        Q=plus(plus([12*(2*r-3+2*y)*a for a in Y2],[3*E*a for a in Y]),[-N*y])
    v,th=1-t*y,1-y
    K=mul(Y,[O-y,-O])
    H=mul(lin(0),lin(r))
    W3=mul(mul(Q,K),lin(v))
    row=mul(W3,H)
    m=[integrate(row,j) for j in range(4)]
    D=m[0]*m[2]-m[1]**2
    sigma=(m[0]*m[3]-m[1]*m[2])/D
    tau=(m[1]*m[3]-m[2]**2)/D

    hull=mul(row,[tau,-sigma,O])
    Lag=[sum((hull[k]/(k-j) for k in range(j+1,10)),Z) for j in range(9)]
    W1=mul(K,K)
    Wd=mul(K,mul([v,-O],[2-y,R(-2)]))
    def back(a):
        return minus([integrate(a)],[Z]+[z/(j+1) for j,z in enumerate(a)])
    Jd=back(Wd)
    assert plus(plus([2*z for z in Jd],back(W1)),mul(lin(v),W1))==[]
    c=t**3*(6*t*t-15*t+10)
    AA=evalx(Lag,th)/(1-th)
    BB=(evalx(Lag,v)*c/(1-v)-AA)/(v-th)
    Rg=mul([y**5/60,-y**5/60],[AA-th*BB,BB])
    ell=mod(mul(inv(mod(mul(Lag,Wd),Q),Q),plus(mul(Lag,Jd),Rg)),Q)
    assert len(ell)<=2
    Ip=[Z]+[z/(j+1) for j,z in enumerate(mul(Q,H))]
    QH=mul(Q,H)
    mu=integrate(mul(Ip,W3))
    base=mul(W3,QH)
    LL0,LL1=[integrate(base,j) for j in range(2)]
    def gate(Ap):
        cross=integrate(mul(Ap,Ip))
        n0,n1=[integrate(mul(Ap,QH),j) for j in range(2)]
        return A(LL1*cross-mu*n1,mu*n0-LL0*cross)
    G=gate(Jd)
    M=gate(mul(ell,Wd))
    qguard=evalx(Q,A(0,1)).norm().p
    return [G.norm().p,M.norm().p,(G.a*M.b-G.b*M.a).p],qguard

def axis(p,j):
    d=p.to_dict()
    assert all(k[1-j]==0 for k in d)
    return UP([d.get((i,0) if j==0 else (0,i),0) for i in range(p.degrees()[j]+1)])
def gcd(polys):
    a,*xs=polys
    for b in xs:
        a=a.gcd(b)
    return a
def spec(p,r):
    d={}
    for (i,j),v in p.to_dict().items():
        d[j]=d.get(j,0)+v*r**i
    return UP([d.get(i,0) for i in range(max(d)+1)])

if __name__=="__main__":
    polys,_=build(True)
    assert [z.degrees() for z in polys]==[(14,0),(32,0),(18,0)]
    assert gcd([axis(x,0) for x in polys])==1
    print("Exceptional earliest r=y=3/4: exact t gcd 1.")

    polys,qguard=build(False)
    assert [z.degrees() for z in polys]==[(34,36),(82,84),(46,48)]
    assert polys[2]%s0**3==0
    polys[2]//=s0**3
    assert sorted((q.degrees(),k) for q,k in polys[2].factor()[1])==[((7,7),1),((39,38),1)]
    print("Generic guarded pair of norms and cross: (34,36), (82,84), (46,45). Cross factors (7,7) and (39,38).")
    E=6*r0*r0-16*r0+12-6*s0*s0
    N=2*(6*r0*r0-16*r0+12)+6*s0*(2*r0-3)
    G=4*N-3*E
    x=UP([0,1])
    L=x-F(3,4)
    H=x*x-F(8,3)*x+2
    for j,p in enumerate((H**8,x**16)):
        Rj=[axis(G.resultant(z,1-j),j) for z in polys]
        assert [r.degree() for r in Rj]==[98,236,122]
        assert gcd(Rj)==L**14*p
    assert gcd([spec(z,F(3,4)) for z in [G,*polys]])==L
    print("t=3/4: only the positive r-quadratic and r=3/4 in projection; r=3/4 forces exactly y=3/4.")
