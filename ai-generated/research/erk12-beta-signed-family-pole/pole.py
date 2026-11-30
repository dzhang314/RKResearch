"""Exact real guards for the nonlocalized signed rank-three pole entrance."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-signed-family-phase'))
from circuit import Q,I,s,X,E,S,J,Q0,nu,N7,T5,INIT,ev,add,sc,mul,nod,ip,cif,rem,atnode,expr,co,bracket,clean,ell

U=Q(3,20);T=Q(4,5)
F=[-E,Q(1)]
P6=mul([-S,Q(1)],T5)
assert mul(F,P6)==N7
QE=atnode(N7,E,nu)
assert QE<0 and Q0>0 and ev(J,E)!=0
assert all(nu([Q(0)]*j+N7)==0 for j in range(4))
inv=co(s.invert(expr(mul(F,F)),expr(P6),X))
after=lambda P:nu(P)-QE*ev(P,E)
Lam=lambda P:after(rem(mul(P,inv),P6))+ev(P,E)

def exact_moments():
    for j in range(11):
        base=Q(1,(j+1)*(j+2))-QE*E**j-Q0*(j==0)
        assert Lam([0]*j+mul(F,F))==base
    for j in range(8):
        assert Lam([0]*j+mul(F,P6))==0
    for j in range(5):
        assert Lam([0]*j+mul(P6,P6))==ev(P6,E)**2*E**j
    assert all(nu([0]*j+J)==0 for j in range(6))
    assert nu(mul(J,J))==0

def linterp(a,b,fa,fb):
    u=(fb-fa)/(b-a)
    return [fa-u*a,u]

def gate_basis(y):
    f0=nod([0,E,U,y])
    aux=linterp(U,y,-ev(P6,U)/(U*(U-E)),-ev(P6,y)/(y*(y-E)))
    f1=mul([0,-E,1],aux)
    H=[]
    for f in [f0,f1]:
        F0=ip(f)
        integral=add(F0,sc(J,-ev(F0,E)/ev(J,E)))
        k=linterp(U,y,-ev(integral,U)/ev(P6,U),-ev(integral,y)/ev(P6,y))
        H.append(add(integral,mul(P6,k)))
    return [f0,f1],H

def gate(y,z):
    _,R=gate_basis(y)
    return [ev(r,z)/((z-U)*(z-y))for r in R]

class D:
    """Two-coordinate exact outward automatic derivative."""
    __slots__=("v","g")
    def __init__(self,v,g=None):
        self.v=I.box(v);self.g=[I(0),I(0)]if g is None else [I.box(u)for u in g]
    @staticmethod
    def cast(a):return a if isinstance(a,D)else D(a)
    def __add__(a,b):
        b=D.cast(b);return D(a.v+b.v,[u+v for u,v in zip(a.g,b.g,strict=True)])
    __radd__=__add__
    def __neg__(a):return D(-a.v,[-u for u in a.g])
    def __sub__(a,b):return a+-D.cast(b)
    def __rsub__(a,b):return D.cast(b)+-a
    def __mul__(a,b):
        b=D.cast(b);return D(a.v*b.v,[a.v*v+b.v*u for u,v in zip(a.g,b.g,strict=True)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=D.cast(b)
        v=a.v/b.v
        return D(v,[(u-v*w)/b.v for u,w in zip(a.g,b.g,strict=True)])
    def __rtruediv__(a,b):return D.cast(b)/a

CENT=list(map(Q,[
    "0.1793234154353929310283126725534409777628726146581903398502145076299320244185364419035553392746381079",
    "0.7805104827702027731415714051543987536261926551969538866800830450089522448246123163419703410272191108"]))
RAD=Q(1,1<<230)
mag=lambda D:max(abs(D.lo),abs(D.hi))
mid=lambda D:(D.lo+D.hi)/2

def root():
    cube=[I(x-RAD,x+RAD)for x in CENT]
    sample=gate(*[D(c,[int(i==j)for j in range(2)])for i,c in enumerate(CENT)])
    outer=gate(*[D(c,[int(i==j)for j in range(2)])for i,c in enumerate(cube)])
    a,b=map(mid,sample[0].g);c,d=map(mid,sample[1].g);den=a*d-b*c
    M=[[d/den,-b/den],[-c/den,a/den]] # exact rational inverse of the enclosed-center midpoints
    shift=max(mag(sum(m*v.v for m,v in zip(row,sample,strict=True)))for row in M)
    gain=max(sum(mag(int(i==j)-sum(m*v.g[j]for m,v in zip(row,outer,strict=True)))for j in range(2))
             for i,row in enumerate(M))
    assert shift<RAD/(1<<80) and gain<Q(1,1<<185)
    print('Exact rational 2x2 contraction: center offset/radius < 2^-80; derivative norm < 2^-185.',flush=True)
    return cube

def qmon(A,B):
    W=list(A);d=len(B)-1
    assert B[-1]==1 or (isinstance(B[-1],I) and B[-1].lo==B[-1].hi==1)
    out=[0]*max(1,len(A)-d)
    while len(W)>d:
        c=W.pop();i=len(W)-d;out[i]=c
        for j,v in enumerate(B[:-1]):W[i+j]-=c*v
    return out

def fourth(y,z):
    f,R=gate_basis(y)
    k=(ev(f[1],z)+ev(P6,z))/ev(f[0],z)
    g=add(f[1],sc(f[0],-k))
    H=add(R[1],sc(R[0],-k))
    # The exact root gates give the three factors used in this monic division.
    quart=qmon(H,nod([U,y,z]))
    return g,quart

def ibro(A,l,h,steps=140):
    a=I.box(ev(A,l)).sign();b=I.box(ev(A,h)).sign()
    assert a*b==-1, (float(l),float(h),a,b)
    for _ in range(steps):
        m=(l+h)/2
        c=I.box(ev(A,m)).sign()
        if not c:break
        if c==a:l=m
        else:h=m
    return I(l,h)

def derivative(A):return [i*a for i,a in enumerate(A)if i]

def family():
    last=Q(1,7)
    m0=QE-last;m1=-last;m2=-1-last
    b=(4*m2-m0)/3
    a=(m0-b-2*(m1+b))/2;c=(m0-b+2*(m1+b))/2
    p=[a,b,c,last];u=[-Q(1,2),-1,Q(1,2),1]
    assert [sum(a*t**j for a,t in zip(p,u,strict=True))for j in range(3)]==[QE,0,-1]
    assert all(p)
    return p

def clocks():
    exact_moments()
    y,z=root()
    g,Q4=fourth(y,z)
    wb=(Q(6306,100000),Q(6307,100000))
    assert I.box(ev(derivative(Q4),I(*wb))).sign()
    w=ibro(Q4,*wb)
    assert I.box(ev(g,w)+ev(P6,w)).sign()
    assert U!=E/2
    initial=[I(U),y,z,w,I(T)]
    assert clean([I(0),I(E)]+initial)
    assert all(I.box(ev(P6,t)).sign()for t in initial)
    # Positive seven-site reference; the perturbed root clocks are all
    # algebraic ordered by their already disjoint real sign brackets.
    r0=[bracket(T5,a,b)for a,b in INIT]
    r=sorted(r0+[I(S),I(E)],key=lambda v:v.lo)
    assert clean(r+initial+[I(0)])
    assert all(I.box(atnode(N7,t,nu)).sign()==1 for t in r0+[I(S)])
    ww=[I(1)if t.lo<=E<=t.hi else atnode(N7,t,nu)/(t-E)**2 for t in r]
    B5=nod(initial)
    d=[ev(B5,u)for u in r]
    assert all(x.sign()==1 for x in d)
    var=nod(r)
    cof=[cif(var,u)for u in r];drv=[ev(A,u)for A,u in zip(cof,r,strict=True)]
    kap=1/sum(1/(a*b*c*c)for a,b,c in zip(ww,d,drv,strict=True))
    assert kap.sign()==1
    V=[I(0)]*7
    for a,b,c,w0 in zip(ww,d,drv,cof,strict=True):
        V=add(V,sc(w0,kap/(a*b*c*c)))
    # Leading coefficient is one by the exact defining normalization of kap.
    V[-1]=1
    final=[ibro(V,l.hi,h.lo,136)for l,h in zip(r,r[1:])]
    allc=initial+final
    assert clean(r+allc+[I(0)])
    N11=mul(B5,V)
    weights=[-kap*(u-E)**2/(ev(N7,u)*ev(derivative(N11),u))for u in allc]
    assert len(weights)==11 and all(p.sign()for p in weights)
    sig=(sum(p.sign()==1 for p in weights)+1,sum(p.sign()==-1 for p in weights)+2)
    assert sig==(10,4)
    p=family()
    print('Exact real ordinary ingress x,y,z,w,t:',*[u.show()for u in initial],flush=True)
    print('Six real final clocks:',*[u.show()for u in final],flush=True)
    print('Guarded signed moments at e: mu0=',float(QE),'mu1=0, mu2=-1; all 16 physical masses live, signature',sig,flush=True)
    return y,z,w,allc,weights

if __name__=='__main__':clocks()
