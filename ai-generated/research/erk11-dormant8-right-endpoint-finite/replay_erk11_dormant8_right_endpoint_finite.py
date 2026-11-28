#!/usr/bin/env python3
"""Finite right-second-pool endpoint mask, dormant 8 / active 9. Requires python-flint 0.9.0."""
import flint
from time import monotonic
from time import monotonic
from itertools import permutations, count
F=flint.fmpq
P=flint.fmpq_poly
C=flint.fmpq_mpoly_ctx.get(('a','b','s'))
a,b,s=C.gens()
zero=C.from_dict({})
one=C.from_dict({(0,0,0):1})
d=1-b; Y=1-s
W=s*s*(s-a)**2
V=(1-s)**2*(s-d)**2
N=[[3,-32,108,-144,66],[-32,388,-1404,1956,-924],[108,-1404,5316,-7644,3696],
   [-144,1956,-7644,11256,-5544],[66,-924,3696,-5544,2772]]
def dot(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
def prim(f):return C.from_dict({(i,j,k+1):c/(k+1) for (i,j,k),c in f.to_dict().items()})
def it(f,shift=0):
 o={}
 for (i,j,k),c in f.to_dict().items():o[(i,j,0)]=o.get((i,j,0),0)+c/(k+shift+1)
 return C.from_dict(o)
def L(t):return [t**(j+1) for j in range(5)]
def R(t):return [(1-t)*t**j for j in range(5)]
def qdiv(p,g):
 q,r=divmod(p,g)
 assert r.is_zero()
 return q
C2d=flint.fmpq_mpoly_ctx.get(('a','b'))
aa,bb=C2d.gens()
one0=C2d.from_dict({(0,0):1})
zero0=C2d.from_dict({})
def dcol(f,k=0):
 return C2d.from_dict({(i,j):v for (i,j,h),v in f.to_dict().items() if h==k})
def fs(poly,u,v,n):
 return sum((dcol(poly,i)*u**i*v**(n-i) for i in range(n+1)),zero0)
def dv(f):
 if f.degrees()[1]!=0:print(f.degrees());assert False
 a0=f.to_dict()
 return P([a0.get((i,0),0) for i in range(f.degrees()[0]+1)])
def rowdot(L,R):return 210*sum((L[i]*N[i][j]*R[j] for i in range(5) for j in range(5)),zero0)
def gcdgeo(f,known):
 for t in known:
  while True:
   h=f.gcd(t)
   if h.total_degree()==0:break
   f=f//h
 return f
qp=P
def monic(f):
    return f/f[f.degree()]


class Rq:
    __slots__=('n','d')
    def __init__(self,n=0,d=None,red=True):
       if type(n)==int or isinstance(n,F):n=one0*n
       if d is None:d=one0
       if type(d)==int or isinstance(d,F):d=one0*d
       assert not d.is_zero()
       if n.is_zero():n,d=zero0,one0
       elif red and d.total_degree()>0:
          h=n.gcd(d)
          if h.total_degree()>0:n,d=n//h,d//h
       self.n,self.d=n,d
    @classmethod
    def wrap(cls,f):
       return f if isinstance(f,Rq) else Rq(f)
    def __repr__(self):return str((self.n.degrees(),self.d.degrees()))
    def __add__(self,v):
       t=Rq.wrap(v); g=self.d.gcd(t.d)
       u,v=self.d//g,t.d//g
       return Rq(v*self.n+u*t.n,u*t.d)
    __radd__=__add__
    def __neg__(self):return Rq(-self.n,self.d,False)
    def __sub__(self,v):return self+-Rq.wrap(v)
    def __rsub__(self,v):return Rq.wrap(v)+-self
    def __mul__(self,v):
       t=Rq.wrap(v)
       if self.n.is_zero() or t.n.is_zero():return Rq()
       h=self.n.gcd(t.d);j=t.n.gcd(self.d)
       return Rq((self.n//h)*(t.n//j),(self.d//j)*(t.d//h),False)
    __rmul__=__mul__
    def __truediv__(self,v):
       t=Rq.wrap(v)
       return self*Rq(t.d,t.n,False)
    def __rtruediv__(self,v):return Rq.wrap(v)/self
    def __pow__(self,n):return Rq(self.n**n,self.d**n,False)

def rqdot(L,R):
    return 210*sum((L[i]*N[i][j]*R[j] for i in range(5) for j in range(5)),Rq(0))


def endpoint_forms():
    wp=prim(W);wq=it(V)-prim(V)
    H,C2,I0,I1,I2=map(dcol,[it(wp*V),it(s*W*wq),it(W*V),it(s*W*V),it(s*s*W*V)])
    zD=H*I1-C2*I0;zN=H*I2-C2*I1;S=C2*zD-H*zN
    G=[aa,bb,aa-(1-bb),H,dcol(it(wp*wq)),zD,S,C2,H-C2,C2-aa*H,C2-(1-bb)*H,
       zN-aa*zD,zN-(1-bb)*zD]
    A,B=Rq(aa),Rq(bb)
    D=1-B
    U=Rq(C2,H);Vv=1-U
    PP=U**3*(6*U**2-15*A*U+10*A**2)/30
    eL=[A**(i+1) for i in range(5)]
    eR=[B*D**i for i in range(5)]
    rs=[Vv*U**i for i in range(5)]
    dl=[Rq(1)]+[Rq(0)]*4
    da=[(i+1)*A**i for i in range(5)]
    e0=[Rq(1)]*5
    ed=[D**i-(B*i*D**(i-1) if i else Rq()) for i in range(5)]
    L8=[U**(i+1)-30*PP*eL[i]/A**5 for i in range(5)]
    r0,r1=rqdot(L8,e0),rqdot(L8,ed)
    R11=[r0*x-r1*y for x,y in zip(ed,e0)]
    l0,l1=rqdot(dl,R11),rqdot(da,R11)
    L7=[l0*x-l1*y for x,y in zip(da,dl)]
    A_R,B_R=rqdot(L7,eR),rqdot(L7,rs)
    R8=[A_R*x-B_R*y for x,y in zip(rs,eR)] # integral scale AR
    dd=rqdot(L8,R8)
    al=rqdot(eL,R11);bl=rqdot(eL,R8)
    rr=rqdot(L8,eR)
    gfull=G+[r0.n,r1.n,l0.n,l1.n,A_R.n,dd.n,al.n]
    print('actual numerator degrees live',[u.degrees() for u in gfull[13:]],flush=True)
    ff=[sum((210*N[i][j]*L8[i] for i in range(5)),Rq()) for j in range(5)]
    k_right=[ff[i]-(ff[i-1] if i else Rq()) for i in range(5)]+[-ff[4]]
    def synth(K,v):
        r=K[-1];c=[r]
        for x in K[-2:0:-1]:
           r=x+v*r;c.append(r)
        return c[::-1]
    def val(K,v):
        r=Rq()
        for t in reversed(K):r=t+v*r
        return r
    q=synth(k_right,D)
    qA=val(q,A)
    Qrow=(A-U)*l1*q[0]-U*l0*qA
    f=U**2*(A-U)/A
    term=A*l1*f*(al*rqdot(dl,R8)-l0*bl)-U*(U-D)*A_R*al*Qrow
    ma=gcdgeo(rr.n,gfull);tt=gcdgeo(term.n,gfull)
    rem=divmod(tt,ma)[1]
    assert ma.degrees()==(11,10) and tt.degrees()==(49,43) and rem.degrees()==(48,37)
    assert not rem.is_zero() and ma.gcd(rem).total_degree()==0
    assert [(p.degrees(),m) for p,m in ma.factor()[1]]==[((11,10),1)]
    # Primitive in b, so no nontrivial vertical fibre is lost in projection.
    T=ma.to_dict()
    g=None
    for j in range(ma.degrees()[1]+1):
        r=P([T.get((i,j),0) for i in range(ma.degrees()[0]+1)])
        if not r.is_zero():g=r if g is None else g.gcd(r)
    assert g is not None and g.degree()==0
    print('exact marker, opposite temporal polynomial, remainder and coefficient content',
          ma.degrees(),tt.degrees(),rem.degrees(),g.degree(),flush=True)
    assert 10*48+37*11==887
    return ma,rem
if __name__=='__main__':
    beg=monotonic()
    endpoint_forms()
    print('seconds',monotonic()-beg,flush=True)
