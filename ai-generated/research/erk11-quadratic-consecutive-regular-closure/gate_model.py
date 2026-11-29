"""Exact consecutive clean slope, coordinate square and intrinsic null-line gate."""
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

from flint import fmpq_poly as UP

def build():
    global sigma,tau
    r,y=R(r0),R(s0)
    e=6*r*r-16*r+12
    E=e-6*y*y
    N=2*e+6*y*(2*r-3)
    t=N/E
    v,th=1-t*y,1-y
    Y=[O,-O]
    Q=plus(plus([12*(2*r-3+2*y)*a for a in mul(Y,Y)], [3*E*a for a in Y]),[-N*y])
    H=mul(lin(Z),lin(r))
    K=mul(Y,[O-y,-O])
    # Scale X-v by E in the ordinary two-charge row, and Wdagger by E
    # in the chronological slope, to reproduce the exact small guard polynomials.
    RX=[N*y-E,E]
    Wd=[-a for a in mul(mul(K,RX),[2-y,R(-2)])]
    def ip(a,j=0):
        return [Z]*(1+j)+[b/(i+j+1) for i,b in enumerate(a)]
    Jd=minus([integrate(Wd)],ip(Wd))
    qh=mul(Q,H)
    w=[integrate(mul(mul(qh,K),RX),j) for j in range(4)]
    a0,a1=[integrate(mul(Jd,qh),j) for j in range(2)]
    D=w[0]*w[2]-w[1]**2
    S=w[0]*w[3]-w[1]*w[2]
    T=w[1]*w[3]-w[2]**2
    F0=(D*a1**2-S*a1*a0+T*a0**2).p
    sigma=S/D
    tau=T/D
    phi=[tau,-sigma,O]
    s=A(0,1)
    u=sigma-s

    hull=Q
    for z in (Z,r,th,O,v):
        hull=mul(hull,lin(z))
    hull=mul(hull,phi)
    Lag=[sum((hull[k]/(k-j) for k in range(j+1,10)),Z) for j in range(9)]
    Hp=[j*hull[j] for j in range(1,10)]
    L0,Lr,Ls=Lag[0],evalx(Lag,r),evalx(mod(Lag,phi),s)
    P0,Pr=Hp[0],evalx(Hp,r)
    Ps=evalx(Q,s)*s*(s-r)*(s-th)*(s-1)*(s-v)*(s-u)
    Leg=[[O],[-O,2*O]]
    for j in range(1,5):
        Leg.append([a/(j+1) for a in minus([(2*j+1)*a for a in mul([-O,2*O],Leg[-1])],
                                        [j*a for a in Leg[-2]])])
    leg0=[a[0] for a in Leg]
    legr=[evalx(a,r) for a in Leg]
    K0r=sum((2*j+1)*leg0[j]*legr[j] for j in range(6))
    Krr=sum((2*j+1)*legr[j]**2 for j in range(6))
    def kps(vals):
        row=[]
        for j,a in enumerate(Leg):
            row=plus(row,[(2*j+1)*vals[j]*z for z in a])
        return evalx(mod(row,phi),s)
    K0s,Krs=kps(leg0),kps(legr)
    Ksp=[]
    for j,a in enumerate(Leg):
        Ksp=plus(Ksp,[(2*j+1)*z for z in mul(a,a)])
    Kss=evalx(mod(Ksp,phi),s)
    fr=-evalx(ip(Q,2),r)
    fs=evalx(mod(minus([r*a for a in ip(Q,1)],ip(Q,2)),phi),s)
    U0,Ur,Us=P0-36*L0,Pr-Krr*Lr,Ps-Kss*Ls
    crr=U0*Us-K0s**2*L0*Ls
    crs=K0r*K0s*L0+U0*Krs
    css=U0*Ur-K0r**2*L0*Lr
    raw_square=fr**2*Lr*crr+2*fr*fs*Lr*Ls*crs+fs**2*Ls*css
    FS=(raw_square.a*a0+raw_square.b*a1).p

    # Normalize the actual backward g at the live theta value.
    # Its value at v is t^3(6t^2-15t+10); at 1 it is zero.
    gth=evalx(Lag,th)/(1-th)
    gvl=(evalx(Lag,v)*t**3*(6*t**2-15*t+10)/(1-v)-gth)/(v-th)
    def rg(x):
        return (1-x)*(gth+gvl*(x-th))
    rg0,rgr,rgs=(rg(x) for x in (Z,r,s))
    ratio=fr*Lr*(U0*rgs+rg0*Ls*K0s)-fs*Ls*(U0*rgr+rg0*Lr*K0r)
    FR=(ratio.a*a0+ratio.b*a1).p
    assert [p.degrees() for p in (F0,FS,FR)]==[(20,22),(123,115),(65,62)]
    guards={
      "slope_zero":(a0.p,a1.p),
      "s_zero":(a1.p,T.p),
      "s_repeats_r":((a1-r*a0).p,(D*r*r-S*r+T).p),
      "ordinary_pivot":(D.p,(a0*T-a1*S).p),
    }
    return F0,FS,FR,guards

def axis(p,j):
    d=p.to_dict()
    assert all(z[1-j]==0 for z in d)
    return UP([d.get((i,0) if j==0 else (0,i),0) for i in range(p.degrees()[j]+1)])

def spec_r(p,z):
    co={}
    for (i,j),a in p.to_dict().items():
        co[j]=co.get(j,0)+a*z**i
    return UP([co.get(i,0) for i in range(max(co)+1)])
