"""Outward exact rational contraction for the parallel rough/ordinary echo gates."""
from pathlib import Path
from fractions import Fraction as QF
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-released-five-fourth-hole'))
from scalar import I,orient,co,bracket,J,D,wm,Q,ibro
from math import prod
import mpmath as mp

def ev(p,q):
    z=q*0
    for a in reversed(p):z=z*q+a
    return z

def add(a,b):
    return [x+y for x,y in zip(list(a)+[0]*max(0,len(b)-len(a)),list(b)+[0]*max(0,len(a)-len(b)),strict=True)]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def xy(a,k):return [x*k for x in a]
def nod(v):
    q=[1]
    for x in v:q=mul(q,[-x,1])
    return q
def deriv(a):return [j*v for j,v in enumerate(a)if j]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def cross(a,b):
    return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def det(a):
    return dot(a[0],cross(a[1],a[2]))
def B1(z):return (1+2*z)/3
def B2(z):return (1+2*z+3*z*z)/6

class AD:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        self.v=I.box(v);self.g=[I(0)]*3 if g is None else list(map(I.box,g))
    @staticmethod
    def cast(v):return v if isinstance(v,AD)else AD(v)
    def __add__(a,b):
        b=AD.cast(b)
        return AD(a.v+b.v,[x+y for x,y in zip(a.g,b.g,strict=True)])
    __radd__=__add__
    def __neg__(a):return AD(-a.v,[-x for x in a.g])
    def __sub__(a,b):return a+-AD.cast(b)
    def __rsub__(a,b):return AD.cast(b)+-a
    def __mul__(a,b):
        b=AD.cast(b)
        return AD(a.v*b.v,[x*b.v+a.v*y for x,y in zip(a.g,b.g,strict=True)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=AD.cast(b)
        v=a.v/b.v
        return AD(v,[(x-v*y)/b.v for x,y in zip(a.g,b.g,strict=True)])
    def __rtruediv__(a,b):return AD.cast(b)/a
    def __pow__(a,k):
        x=AD(1)
        for _ in range(k):x=x*a
        return x
    def sqrt(a):
        v=a.v.sqrt()
        return AD(v,[x/(2*v)for x in a.g])

def Ref():
    _,_,_,M=orient()
    bx=bracket(list(map(lambda v:QF(str(v)),co(M))),QF(147,1000),QF(148,1000),300)
    jj=list(map(lambda v:QF(str(v)),co(J)))
    rr=[bracket(jj,QF(i,100),QF(k,100),295)for i,k in [(8,9),(26,27),(73,74),(91,92)]]
    yy=rr.pop(1)
    W=list(map(lambda v:QF(str(v)),co(wm(D,lambda p:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(p)))))))
    return bx,yy,rr,W

def environment(lift):
    bx,yy,rr,W=BASE
    return dict(x=lift(bx),y=lift(yy),rr=[lift(s)for s in rr],W=list(map(lift,W)),
                e=lift(QF(1,2)),Bm=list(map(lift,map(QF,['-413/132','-7/11','-17/132','-3/176','1/176','1/132']))))

def core(n,data,more=False):
    u,h,d=n
    x,y,rr,W,e,Bm=[data[k]for k in ('x','y','rr','W','e','Bm')]
    J=nod(rr);S=-J[2];e2=J[1];j1=ev(J,1);z=1-u
    h3=h+3*z;h4=4*h+3*z
    A=-h3/(2*z*h);w=-h/h4
    M1=h+1-S;M0=A*j1-1-M1;M=[M0,M1,1];Ju=ev(J,u)
    f0=-j1*h3*h4-2*z*z*h*h4*(u+2+h-S)+2*Ju*h*h3
    Wj=[2*ev(M,r)/((1-r)*ev(deriv(J),r))for r in rr]
    W2=[a/(r-u)for a,r in zip(Wj,rr,strict=True)]
    mn=lambda v:[sum(a*r**j for a,r in zip(v,rr,strict=True))for j in range(4)]
    m2=mn(W2)
    H2=cross(m2[:3],m2[1:])
    def vector(v):
        m=-ev(M,v)/ev(J,v)
        return [m,B1(v)*m+QF(2,3),
                B2(v)*m+(h+1+v)/2+QF(1,3)]
    f1=dot(H2,vector(d))
    # C3 is forced by the early donor d and the ordinary reference
    # residues. This identity does not depend on the later P2(1) choice.
    R2=[0,0,0]
    for j,r in enumerate(rr):
        l=nod([q for i,q in enumerate(rr)if i!=j])
        shift=(2*(r-e)*ev(M,r))/((r-x)*(r-u)*(1-r)*ev(W,r)*ev(deriv(J),r))
        R2=add(R2,xy(l,shift))
    rho=-ev(J,d)/ev(R2,d)
    C3=add(J,xy(R2,rho))
    bb=C3[2]+d;cc=C3[1]+bb*d
    s=(bb*bb-4*cc).sqrt() if isinstance(bb,(AD,I)) else mp.sqrt(bb*bb-4*cc)
    d0=(-bb-s)/2;d1=(-bb+s)/2
    m1=mn([a/(r-d)for a,r in zip(W2,rr,strict=True)])
    H1=cross(m1[:3],m1[1:])
    f=lambda q:dot(H1,vector(q))
    two=(f(u)-f(d))/(u-d)
    three=(two-(f(d)-f(d1))/(d-d1))/(u-d1)
    E0=dot(Bm[:5],nod([0,x,y,d0]))
    E1=dot(Bm,nod([0,x,y,d0,d1]))
    f2=three-E0*two/E1
    if not more:return [f0,f1,f2]
    C=M0-e2+S*(h+1)
    DG=(2*h+3+3*C)/6-u*u
    num=z+2*h/3
    ms=lambda v:2*((A*(1-v)-1)*z-(h+1-v))
    ns=lambda v:2*((A*(1-v)-1)*z*(1+u)-C-h-1+(h+2)*v)
    R=lambda v:num*ns(v)-DG*ms(v)
    rden=R(1)-R(0)
    v=-R(0)/rden;mu=num/ms(v)
    B=A*(1-v)-1;g=h+1-v;beta=C-(h+1)*v
    Dd=g-beta
    a=(g*(2*Dd+3*beta)-2*Dd*B)/(3*g*g-2*Dd*B)
    k=beta-g*a; lam=Dd/(3*k)
    delta=1-2*B*mu
    Z=add(mul(nod([v,a]),M),xy(mul([g-a,1],J),-1))
    L=u*0-QF(1,40) # fixed rational P2(1)
    pd=(k*j1-L*(ev(deriv(Z),1)-g*ev(deriv(J),1)/(2*lam)))/ev(Z,1)
    P2=[L+1-pd,pd-2,1]
    disc=P2[1]**2-4*P2[0]
    sd=disc.sqrt() if isinstance(disc,(I,AD))else mp.sqrt(disc)
    b=(-P2[1]-sd)/2;t=(-P2[1]+sd)/2
    P3=mul([-a,1],P2);P4=mul([-v,1],P3)
    K=[g*L/(2*lam)-k,k]
    G=add(K,add(xy(P2,g),P3))
    rr0=xy(add(mul(P4,M),xy(mul(G,J),-1)),2)
    # (1-X)^2*L1 known at a zero of the gate; the constant and linear
    # coefficients recover L1 without high-degree interval cancellation.
    L1=[rr0[0],rr0[1]+2*rr0[0]]
    return dict(J=J,e=e,x=x,y=y,v=v,a=a,b=b,t=t,d0=d0,d1=d1,d2=d,u=u,h=h,A=A,w=w,M=M,lam=lam,mu=mu,delta=delta,
                rho=rho,g=g,k=k,K=K,G=G,C3=C3,E1=E1,L1=L1,P2=P2,P3=P3,P4=P4,rr=rr,W=W,
                early2=H2,early1=H1,m1=m1,vector=vector)

def fq_m(v):
    if isinstance(v,I):v=(v.lo+v.hi)/2
    a=QF(v)
    return mp.mpf(a.numerator)/int(a.denominator)

def center():
    mp.mp.dps=100
    dat=environment(fq_m)
    q=mp.findroot(lambda u,h,d:core([u,h,d],dat),
          ('0.11959181940212622','-0.691362192902703','0.9648010266263483'),
          tol=mp.mpf('1e-90'),maxsteps=30)
    for z in q:print(mp.nstr(z,91))
    print([mp.nstr(v,5)for v in core(q,dat)])
    return q

CENT=[
 '0.1195918194021333105784073853278153363702824785670377402835734804335758329567550902122429594',
 '-0.6913621929027043262651995826479227758010069811664297161572202506720428525111147786795465885',
 '0.9648010266263476487594245013666618119843331012024325132120323883366265010764673534064177239',
]

def contract():
    exact=environment(I.box)
    C=list(map(QF,CENT))
    rad=QF(1,2**155)
    boxes=[I(c-rad,c+rad)for c in C]
    mid=lambda p:(p.lo+p.hi)/2
    mag=lambda p:max(abs(p.lo),abs(p.hi))
    def jet(v):return core([AD(z,[int(i==j)for j in range(3)])for i,z in enumerate(v)],environment(AD))
    Fc=jet(C);Fbox=jet(boxes)
    mat=[[mid(q)for q in v.g]for v in Fc]
    dv=det(mat);assert dv
    trans=list(zip(*mat,strict=True))
    lin=[xy(cross(trans[(i+1)%3],trans[(i+2)%3]),1/dv)for i in range(3)]
    n0=max(mag(dot(r,[q.v for q in Fc]))for r in lin)
    n1=max(sum(mag(int(i==j)-sum(a*v.g[j]for a,v in zip(r,Fbox,strict=True)))for j in range(3))for i,r in enumerate(lin))
    print('Contraction displacement/radius',float(n0/rad),'gain',float(n1),flush=True)
    assert n0<rad/(2**115) and n1<QF(1,2**115)
    p=core(boxes,exact,True)
    eff=[I(0),p['x'],p['y'],p['d0'],p['d1'],p['d2'],p['u'],p['v'],p['a'],p['b'],p['t'],p['e'],I(1)]
    assert all((a-b).sign()for i,a in enumerate(eff+list(p['rr']))for b in (eff+list(p['rr']))[:i])
    assert all(p[key].sign()for key in ('rho','mu','lam','g','delta','E1'))
    assert all(ev(p['L1'],c).sign()for c in eff[1:11]+[I(0)])
    assert all(ev(p['M'],q).sign()for q in (*(p['rr']),p['u'],p['d1'],p['d2']))
    assert any(v.sign()for v in p['early1'])and any(v.sign()for v in p['early2'])
    print('Actual chronology clocks:',[(k,p[k].show())for k in ('x','y','d0','e','d1','d2','u','v','a','b','t')],flush=True)
    return p

BASE=Ref()
if __name__=='__main__':
    if '--center'in sys.argv:center()
    else:contract()
