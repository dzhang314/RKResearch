#!/usr/bin/env python3
"""Complete right initial loss, dormant 8 / active 9. Requires python-flint 0.9.0."""
import flint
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


def residue(p,a0,b0):
    C=flint.fmpz_mod_poly_ctx(p)
    r=lambda q:int(q.numerator)*pow(int(q.denominator),-1,p)%p
    a=C([a0])[0]
    b=C([b0])[0]
    z=C([0])[0]
    def ev(f):
        return sum((r(c)*a**i*b**j for (i,j),c in f.to_dict().items()),z)
    def spec(f):
        v=[z]*(f.degrees()[1]+1)
        for (i,j),c in f.to_dict().items():v[j]+=r(c)*a**i
        return C(v)
    return C,a,b,r,ev,spec


def good_A(F,p,a0):
    assert flint.fmpz(p).is_prime()
    C,a,b,red,ev,spec=residue(p,a0,0)
    f=C([red(q) for q in monic(F).coeffs()])
    assert f.degree()==F.degree() and f(a)==0 and f.derivative()(a)!=0
    return int(f.derivative()(a))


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


def geometry():
    p=prim(W); q=it(V)-prim(V)
    H,C1,C2,J,I0,I1,I2=map(dcol,[it(p*V),it(s*p*V),it(s*W*q),it(p*q),
                                    it(W*V),it(s*W*V),it(s*s*W*V)])
    zD=H*I1-C2*I0; zN=H*I2-C2*I1; S=C2*zD-H*zN
    g=[aa,bb,aa-(1-bb),H,J,zD,S,C2,H-C2,
       C2-aa*H,C2-(1-bb)*H,zN-aa*zD,zN-(1-bb)*zD]
    aa0,bb0=Rq(aa),Rq(bb)
    u=Rq(C2,H); dd=1-bb0
    pu=u**3*(6*u**2-15*aa0*u+10*aa0**2)/30
    ellA=[aa0**(i+1) for i in range(5)]
    d0=[Rq(1)]+[Rq(0)]*4
    da=[(i+1)*aa0**i for i in range(5)]
    e0=[Rq(1)]*5
    ed=[dd**i-(bb0*i*dd**(i-1) if i else Rq(0)) for i in range(5)]
    L8=[u**(i+1)-30*pu*ellA[i]/aa0**5 for i in range(5)]
    r0,r1=rqdot(L8,e0),rqdot(L8,ed)
    R11=[r0*w-r1*v for w,v in zip(ed,e0)]
    l0,l1=rqdot(d0,R11),rqdot(da,R11)
    A_L=rqdot(ellA,R11)
    dr=[]
    for rr,rd in zip(R(s),R(d)):
        Q=qdiv(b**5*rr-30*q*rd-b**5*(1-s),(1-s)**2)
        dr.append(Rq(fs(Q,zN,zD,3),bb**5*zD**3))
    K=rqdot(d0,e0)*rqdot(da,ed)-rqdot(d0,ed)*rqdot(da,e0)
    right=tuple(gcdgeo(t.n,g) for t in [r0,r1,rqdot(L8,dr)])
    left=tuple(gcdgeo(t.n,g) for t in [l0,l1,A_L])
    for j,Xs in enumerate([right,left]):
        assert [v.degrees() for v in Xs]==[[(11,6),(11,10),(23,20)],[(8,7),(10,7),(9,9)]][j]
        assert Xs[0].gcd(Xs[1]).total_degree()==0
        print(['right','left'][j], 'exact slope equations', [v.degrees() for v in Xs], flush=True)
    return right,left,g,K.n
def detn(M):
    d=len(M)
    return sum(((-1)**sum(i>j for h,i in enumerate(ids) for j in ids[h+1:])*
        product([row[x] for row,x in zip(M,ids)]) for ids in permutations(range(d))),M[0][0]*0)
def product(xs):
    z=1
    for x in xs:z=z*x
    return z
def eta_system(C,a,b):
    X=C.gen();Y=1-X;ze=C([0])[0];un=C([1])[0];d=1-b
    W=X**2*(X-a)**2;V=(1-X)**2*(X-d)**2
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    P=ip(W);Q=it(V)-ip(V)
    H=it(P*V);CL=it(X*P*V);CR=it(X*W*Q);J=it(P*Q)
    I0,I1,I2=(it(W*V,i) for i in range(3))
    s=CR/H;z=(I2-s*I1)/(I1-s*I0)
    assert all(q!=0 for q in [a,b,s,1-s,s-a,s-d,z-a,z-d,z-s,J])
    Yz=1-z
    t=C.gen()
    one=C([un]);zero=C([ze])
    def dt(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
    D0=[one]+[zero]*4;Da=[one*((i+1)*a**i) for i in range(5)]
    E0=[one]*5;Ed=[one*(d**i-b*i*d**(i-1)) if i else one for i in range(5)]
    LA=[one*a**(i+1) for i in range(5)]
    RD=[one*(b*d**i) for i in range(5)];RS=[one*((1-s)*s**i) for i in range(5)]
    L8=[one*(s**(i+1)-P(s)*a**(i+1)/P(a)) for i in range(5)]
    r80,r81=dt(L8,E0),dt(L8,Ed)
    assert r80.is_zero() and r81.is_zero()
    R8=[q+t*r for q,r in zip(RS,RD)]
    D8=dt(L8,R8)
    LA0,LA1=dt(D0,R8),dt(Da,R8)
    L7=[LA0*w-LA1*v for w,v in zip(Da,D0)]
    r0,r1=dt(L7,E0),dt(L7,Ed)
    R11=[r0*w-r1*v for w,v in zip(Ed,E0)]
    l0,l1=dt(D0,R11),dt(Da,R11)
    A_L=dt(LA,R11); A_R=dt(L7,RD)
    Aq=X*(1-X)*(X-a)*(X-d)
    M=[[D8*it(Aq,i+j)-one*s**(i+j)*Aq(s) for j in range(5)] for i in range(3)]
    TR=[]
    rowZ=[]
    for i in range(5):
        e,rem=divmod(Y*X**i-Q*b*d**i/Q(d),Y*(Y-b))
        assert rem.is_zero()
        rowZ.append(one*e(z))
    ee=dt(L7,rowZ)
    for k in range(5):
       TR.append(ee*((b-Yz)*r1-Yz*r0*d**k)+r0*r1*z**k)
    print('s,z',int(s),int(z),'eta guards',[(label,[int(t) for t in v.coeffs()]) for label,v in [
      ('D8',D8),('L7 slope0',LA0),('L7 slope1',LA1),('R11 slope0',r0),('R11 slope1',r1),('L9 slope0',l0),('L9 slope1',l1)
    ]],flush=True)
    ll=LA0.gcd(LA1);kk=r0.gcd(r1);mm=l0.gcd(l1)
    assert ll.degree()==kk.degree()==mm.degree()==0
    assert all(x.degree()==1 for x in [D8,LA0,LA1,r0,r1,l0,l1])
    print('paired slope polynomial gcds',ll,kk,mm,flush=True)

    # The determinant cofactor of M|TR always has Δ8², since at most
    # one rank-one evaluation correction contributes to the moment minors.
    mat=M+[TR]
    qq=[]
    for j in range(5):
       Qp=(-1)**j*detn([r[:j]+r[j+1:] for r in mat])
       zz,rr=divmod(Qp,D8**2)
       assert rr.is_zero()
       qq.append(zz)
    print('eta raw degree bound3 coefficients', [s.degree() for s in qq],flush=True)
    def val(u,y):
       return sum((t*y**i for i,t in enumerate(u)),zero)
    def raw(Xq,w,l0,l1):
        h=w/2
        t=2*(l0*val(Xq,w)+l1*Xq[0])
        v=8*l0*l1*val(Xq,h)
        ww=w**3*l0*l1*Xq[4]
        B=-2*w*l1*Xq[0]
        A=w**3*l0*l1*(Xq[3]+3*w*Xq[4]/2)+v+(l0-l1)*t
        slope=t*A-ww*B
        return v*B-h*slope,slope
    from math import comb
    QY=[sum(((-1)**i*comb(j,i)*qq[j] for j in range(i,5)),zero) for i in range(5)]
    P0,P1=raw(qq,a,l0,l1)
    Q0,Q1=raw(QY,b,r0,r1)
    M=P0*Q1+P1*(Q0+Q1)
    assert M.degree()==18
    print('eta raw physical first-pool mark',M.degree(),[(f.degree(),n,f) for f,n in M.factor()[1]],flush=True)
    gg=[('D8',D8),('l0',l0),('l1',l1),('r0',r0),('r1',r1),('LA0',LA0),('LA1',LA1),('AL',A_L),('AR',A_R)]
    return M,qq,gg


from math import lcm, comb
from functools import reduce, lru_cache
Z=flint.fmpz_poly
def intpol(H):
    den=lcm(*[int(x.denominator) for x in H.coeffs()])
    return Z([int(x*den) for x in H.coeffs()])
def pr(H):
    while H and H[-1].is_zero():H.pop()
    if not H:return H,Z([1])
    g=reduce(lambda a,b:a.gcd(b),H)
    rr=[]
    for f in H:
       q,r=divmod(f,g);assert r.is_zero()
       rr.append(q)
    return rr,g
def Bp(t):
    a,b=t.degrees();tab=t.to_dict()
    den=lcm(*[int(c.denominator) for c in tab.values()])
    x=[Z([int(tab.get((i,j),0)*den) for i in range(a+1)]) for j in range(b+1)]
    return pr(x)[0]
def read():
    r,l,G,K=geometry()
    ff,=[monic(f) for f,m in dv(r[0].resultant(r[1],'b')).gcd(dv(r[0].resultant(r[2],'b'))).factor()[1] if f.degree()==57]
    fi=intpol(ff)
    now=monotonic()
    A,B=Bp(r[1]),Bp(r[0])
    while B:
      D=A[:]
      while len(D)>=len(B):
         f=D[-1];h=B[-1];z=len(D)-len(B)
         C=[x*h-(B[i-z]*f if i>=z and i-z<len(B) else Z()) for i,x in enumerate(D)]
         D,g=pr(C)
         if g.gcd(fi).degree()==57:
             print('first exact residue zero remainder at b degrees',len(A)-1,len(B)-1,
                   'a degrees',max(x.degree() for x in B),'elapsed',monotonic()-now,flush=True)
             assert len(B)==2 and B[-1].gcd(fi).degree()<57
             n=-B[0];d=B[1]
             return fi,n,d,r,G,K
      print('b next remainder',len(D)-1,max((c.degree() for c in D),default=-1),monotonic()-now,flush=True)
      A,B=B,D
    raise AssertionError('no gcd residue')
class K:
    __slots__=('v',)
    def __init__(self,v=0):
        self.v=(v if isinstance(v,P) else P([v]))%MM
    @staticmethod
    def to(z):return z if isinstance(z,K) else K(z)
    def is_zero(self):return self.v.is_zero()
    def __eq__(self,z):return self.v==K.to(z).v
    def __add__(self,z):
        if isinstance(z,KP):return NotImplemented
        return K(self.v+K.to(z).v)
    __radd__=__add__
    def __neg__(self):return K(-self.v)
    def __sub__(self,z):
        if isinstance(z,KP):return NotImplemented
        return self+-K.to(z)
    def __rsub__(self,z):return -self+K.to(z)
    def __mul__(self,z):
        if isinstance(z,KP):return NotImplemented
        return K(self.v*K.to(z).v)
    __rmul__=__mul__
    def __truediv__(self,z):
        if isinstance(z,KP):return NotImplemented
        return K(self.v*kinv(K.to(z).v))
    def __rtruediv__(self,z):return K.to(z)/self
    def __pow__(self,n):
        if n<0:return (1/self)**(-n)
        if n==0:return K(1)
        if n==1:return self
        u=self**(n//2)
        return u*u*(self if n%2 else 1)
@lru_cache(256)
def kinv(v0):
    v=P([F(i,j) for i,j in v0])
    if v.degree()==0:return P([1/v[0]])
    u,s,t=v.xgcd(MM)
    assert u.degree()==0 and not u.is_zero()
    return s/u[0]
kinv0=kinv
def kinv(v):
    if v.degree()<0:raise ZeroDivisionError()
    return kinv0(tuple((int(x.numerator),int(x.denominator)) for x in v.coeffs()))

class KP:
    __slots__=('q',)
    def __init__(self,q=()):
        self.q=[K.to(v) for v in q]
        self.trim()
    @staticmethod
    def to(z):return z if isinstance(z,KP) else KP([z])
    @staticmethod
    def gen():return KP([0,1])
    def trim(self):
        while self.q and self.q[-1].is_zero():self.q.pop()
    def __getitem__(self,j):return self.q[j] if j<len(self.q) else K()
    def __call__(self,v):
        z=K()
        for q0 in reversed(self.q):z=z*v+q0
        return z
    def degree(self):return len(self.q)-1
    def coeffs(self):return self.q
    def is_zero(self):return len(self.q)==0
    def __neg__(self):return KP([-v for v in self.q])
    def __add__(self,z):
        y=KP.to(z);return KP([self[i]+y[i] for i in range(max(len(self.q),len(y.q)))])
    __radd__=__add__
    def __sub__(self,z):return self+-KP.to(z)
    def __rsub__(self,z):return -self+KP.to(z)
    def __mul__(self,z):
        v=KP.to(z)
        if not self.q or not v.q:return KP()
        a=[K() for i in range(len(self.q)+len(v.q)-1)]
        for i,x in enumerate(self.q):
           for j,y in enumerate(v.q):
              a[i+j]=a[i+j]+x*y
        return KP(a)
    __rmul__=__mul__
    def __truediv__(self,z):return self*(1/K.to(z))
    def __pow__(self,n):
        assert n>=0
        r=KP([1])
        for i in range(n):r=r*self
        return r
    def __divmod__(self,g):
        g=KP.to(g)
        if self.degree()<g.degree():return KP(),self
        assert not g.is_zero()
        i0=1/g.q[-1];r=self.q[:];ret=[K() for i in range(self.degree()-g.degree()+1)]
        while len(r)>=len(g.q):
            j=len(r)-len(g.q);f=r.pop()*i0;ret[j]=f
            for h in range(len(g.q)-1):r[j+h]=r[j+h]-f*g.q[h]
            while r and r[-1].is_zero():r.pop()
        return KP(ret),KP(r)
    def __mod__(self,g):return divmod(self,g)[1]
    def gcd(self,g):
        h=self
        while not g.is_zero():h,g=g,h%g
        return h if h.is_zero() else h/h.q[-1]

def exact_system(C,a,b,beg):
    X=C.gen();Y=1-X;ze=C([0])[0];un=C([1])[0];d=1-b
    W=X**2*(X-a)**2;V=(1-X)**2*(X-d)**2
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    P=ip(W);Q=it(V)-ip(V)
    H=it(P*V);CL=it(X*P*V);CR=it(X*W*Q);J=it(P*Q)
    I0,I1,I2=(it(W*V,i) for i in range(3))
    s=CR/H;z=(I2-s*I1)/(I1-s*I0)
    assert all(q!=0 for q in [a,b,s,1-s,s-a,s-d,z-a,z-d,z-s,J])
    Yz=1-z
    t=C.gen()
    one=C([un]);zero=C([ze])
    def dt(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
    D0=[one]+[zero]*4;Da=[one*((i+1)*a**i) for i in range(5)]
    E0=[one]*5;Ed=[one*(d**i-b*i*d**(i-1)) if i else one for i in range(5)]
    LA=[one*a**(i+1) for i in range(5)]
    RD=[one*(b*d**i) for i in range(5)];RS=[one*((1-s)*s**i) for i in range(5)]
    L8=[one*(s**(i+1)-P(s)*a**(i+1)/P(a)) for i in range(5)]
    r80,r81=dt(L8,E0),dt(L8,Ed)
    assert r80.is_zero() and r81.is_zero()
    R8=[q+t*r for q,r in zip(RS,RD)]
    D8=dt(L8,R8)
    LA0,LA1=dt(D0,R8),dt(Da,R8)
    L7=[LA0*w-LA1*v for w,v in zip(Da,D0)]
    r0,r1=dt(L7,E0),dt(L7,Ed)
    R11=[r0*w-r1*v for w,v in zip(Ed,E0)]
    l0,l1=dt(D0,R11),dt(Da,R11)
    A_L=dt(LA,R11); A_R=dt(L7,RD)
    Aq=X*(1-X)*(X-a)*(X-d)
    M=[[D8*it(Aq,i+j)-one*s**(i+j)*Aq(s) for j in range(5)] for i in range(3)]
    TR=[]
    rowZ=[]
    for i in range(5):
        e,rem=divmod(Y*X**i-Q*b*d**i/Q(d),Y*(Y-b))
        assert rem.is_zero()
        rowZ.append(one*e(z))
    ee=dt(L7,rowZ)
    for k in range(5):
       TR.append(ee*((b-Yz)*r1-Yz*r0*d**k)+r0*r1*z**k)

    print('exact matrix',monotonic()-beg,flush=True)
    A0=[[it(Aq,i+j) for j in range(5)] for i in range(3)]
    up=[s**j*Aq(s) for j in range(5)]
    monic_eval=[s**i for i in range(3)]
    qq=[]
    for j in range(5):
       ks=[h for h in range(5) if j!=h]
       Rj=KP()
       for jj,k in enumerate(ks):
          js=[q for q in ks if q!=k]
          a0=[[A0[i][ii] for ii in js] for i in range(3)]
          t0=detn(a0)
          t1=K()
          for i in range(3):
              gg=[rr[:] for rr in a0]
              gg[i]=[up[ii] for ii in js]
              t1=t1+monic_eval[i]*detn(gg)
          Rj=Rj+(-1)**(j+3+jj)*(D8*t0-t1)*TR[k]
       qq.append(Rj)
    print('exact monomial cofactor degrees',[q.degree() for q in qq],monotonic()-beg,flush=True)
    for slope,at in [(l0,0),(l1,a),(r0,1),(r1,d)]:
       et=-slope[0]/slope[1]
       vals=[x(et) for x in qq]
       mark=sum((c*at**i for i,c in enumerate(vals)),K())
       print('exact deflation evaluation at slope',mark.is_zero(),monotonic()-beg,flush=True)
       assert mark.is_zero()
    return qq,(D8,l0,l1,r0,r1),s,z

def prem(A,B):
    while not A.is_zero() and A.degree()>=B.degree():
        w=A.degree()-B.degree()
        A=B[B.degree()]*A-A[A.degree()]*B*KP([0]*w+[1])
    return A
def eta_data(C,a,b):
    X=C.gen();Y=1-X;ze=C([0])[0];un=C([1])[0];d=1-b
    W=X**2*(X-a)**2;V=(1-X)**2*(X-d)**2
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    P=ip(W);Q=it(V)-ip(V)
    H=it(P*V);CL=it(X*P*V);CR=it(X*W*Q);J=it(P*Q)
    I0,I1,I2=(it(W*V,i) for i in range(3))
    s=CR/H;z=(I2-s*I1)/(I1-s*I0)
    assert all(q!=0 for q in [a,b,s,1-s,s-a,s-d,z-a,z-d,z-s,J])
    Yz=1-z
    t=C.gen()
    one=C([un]);zero=C([ze])
    def dt(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
    D0=[one]+[zero]*4;Da=[one*((i+1)*a**i) for i in range(5)]
    E0=[one]*5;Ed=[one*(d**i-b*i*d**(i-1)) if i else one for i in range(5)]
    LA=[one*a**(i+1) for i in range(5)]
    RD=[one*(b*d**i) for i in range(5)];RS=[one*((1-s)*s**i) for i in range(5)]
    L8=[one*(s**(i+1)-P(s)*a**(i+1)/P(a)) for i in range(5)]
    r80,r81=dt(L8,E0),dt(L8,Ed)
    assert r80.is_zero() and r81.is_zero()
    R8=[q+t*r for q,r in zip(RS,RD)]
    D8=dt(L8,R8)
    LA0,LA1=dt(D0,R8),dt(Da,R8)
    L7=[LA0*w-LA1*v for w,v in zip(Da,D0)]
    r0,r1=dt(L7,E0),dt(L7,Ed)
    R11=[r0*w-r1*v for w,v in zip(Ed,E0)]
    l0,l1=dt(D0,R11),dt(Da,R11)
    A_L=dt(LA,R11); A_R=dt(L7,RD)
    Aq=X*(1-X)*(X-a)*(X-d)
    M=[[D8*it(Aq,i+j)-one*s**(i+j)*Aq(s) for j in range(5)] for i in range(3)]
    TR=[]
    rowZ=[]
    for i in range(5):
        e,rem=divmod(Y*X**i-Q*b*d**i/Q(d),Y*(Y-b))
        assert rem.is_zero()
        rowZ.append(one*e(z))
    ee=dt(L7,rowZ)
    for k in range(5):
       TR.append(ee*((b-Yz)*r1-Yz*r0*d**k)+r0*r1*z**k)
    print('s,z',int(s),int(z),'eta guards',[(label,[int(t) for t in v.coeffs()]) for label,v in [
      ('D8',D8),('L7 slope0',LA0),('L7 slope1',LA1),('R11 slope0',r0),('R11 slope1',r1),('L9 slope0',l0),('L9 slope1',l1)
    ]],flush=True)
    ll=LA0.gcd(LA1);kk=r0.gcd(r1);mm=l0.gcd(l1)
    assert ll.degree()==kk.degree()==mm.degree()==0
    assert all(x.degree()==1 for x in [D8,LA0,LA1,r0,r1,l0,l1])
    print('paired slope polynomial gcds',ll,kk,mm,flush=True)

    # The determinant cofactor of M|TR always has Δ8², since at most
    # one rank-one evaluation correction contributes to the moment minors.
    mat=M+[TR]
    qq=[]
    for j in range(5):
       Qp=(-1)**j*detn([r[:j]+r[j+1:] for r in mat])
       zz,rr=divmod(Qp,D8**2)
       assert rr.is_zero()
       qq.append(zz)
    print('eta raw degree bound3 coefficients', [s.degree() for s in qq],flush=True)
    def val(u,y):
       return sum((t*y**i for i,t in enumerate(u)),zero)
    def raw(Xq,w,l0,l1):
        h=w/2
        t=2*(l0*val(Xq,w)+l1*Xq[0])
        v=8*l0*l1*val(Xq,h)
        ww=w**3*l0*l1*Xq[4]
        B=-2*w*l1*Xq[0]
        A=w**3*l0*l1*(Xq[3]+3*w*Xq[4]/2)+v+(l0-l1)*t
        slope=t*A-ww*B
        return v*B-h*slope,slope
    from math import comb
    QY=[sum(((-1)**i*comb(j,i)*qq[j] for j in range(i,5)),zero) for i in range(5)]
    P0,P1=raw(qq,a,l0,l1)
    Q0,Q1=raw(QY,b,r0,r1)
    mom=M
    M=P0*Q1+P1*(Q0+Q1)
    assert M.degree()==18
    print('eta raw physical first-pool mark',M.degree(),[(f.degree(),n,f) for f,n in M.factor()[1]],flush=True)
    gg=[('D8',D8),('l0',l0),('l1',l1),('r0',r0),('r1',r1),('LA0',LA0),('LA1',LA1),('AL',A_L),('AR',A_R)]

    CLL=A_L*LA0-l0*dt(LA,R8)
    fL=s*s*(a-s)/a
    ALT=[a*l1*CLL*fL*s**j-s*D8*A_L*((a-s)*l1*(un if j==0 else ze)-l0*s*a**j)
         for j in range(5)]
    return M,qq,gg,D8,l0,l1,r0,r1,s,z,I1-s*I0,mom,ALT,TR
def inv_shape(C,w,l,Qt):
  X=C.gen();h=w/2
  l0,l1=l
  L=w*l0-(l0-l1)*X
  phi=X*X*(w-X)
  Uf=Qt(h)/phi(h)
  G,rem=divmod(Qt-Uf*phi,X-h);assert rem.is_zero()
  Bf=G[0]/L[0]
  Tf=(G(w)/L(w)-Bf)/w
  Cq,r=divmod(G-(Tf*X+Bf)*L,X*(X-w));assert r.is_zero()
  Af,Wf=Cq[0],Cq[1]
  assert Cq.degree()<=1
  return Uf,Wf,Tf,Af,Bf

def interpret(C,w,c):
  Uf,Wf,Tf,Af,Bf=c
  if Af==0 or Bf==0:return None
  t=Bf/Af
  P=w*(Uf+(C.gen()-w/2)*(Tf/t-Wf))
  if P.is_zero():return None
  return t,P

def M_at(K,A):
    return K([sum((A[j]/(j-k) for j in range(k+1,A.degree()+1)),K([0])[0]) for k in range(A.degree())])

def normalized_hull(K,Q,P,XL,w):
    X=K.gen()
    A=XL
    N=Q-P*X**2*(w-X)/w
    assert A[0]==Q(0)!=0 and N[0]==Q(0)
    rr=[K([1])[0]]
    for i in range(1,4):
        rr.append((N[i]-A[1]*rr[-1])/A[0])
    H=K(rr)
    assert H.degree()==3 and A*H==N
    return H

def ordinary(C,a,b,Q,rho,l0,l1,r0,r1,s,z,sm):
   X=C.gen();Y=1-X;d=1-b
   ln=inv_shape(C,a,(l0,l1),Q)
   rn=inv_shape(C,b,(r0,r1),Q(Y))
   u=interpret(C,a,ln); v=interpret(C,b,rn)
   assert u is not None and v is not None
   tL,P=u;tR,P1=v;PR=P1(Y)
   assert not P(s).is_zero() and not P(z).is_zero() and not PR(z).is_zero()
   kap=P(z)/PR(z)
   assert PR*kap==P and not kap.is_zero()
   assert not (P(a/2)*P(1-b/2)*Q(s)*Q(z)*Q(0)*Q(1)).is_zero()
   XL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
   XR=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
   fl=X**2*(a-X)/a
   fr=Y**2*(X-d)/(b*kap)
   A=XL*XR
   assert not A(z).is_zero()
   ll=normalized_hull(C,Q,P,XL,a)
   rr=normalized_hull(C,Q(Y),P(Y)/kap,XR(Y),b)(Y)
   H=(A(z)/P(z)*(X-s)-A(s)/P(s)*(X-z))/(z-s)
   lam=A[2]-P[1]*H[1]
   assert A-P*H==lam*(X-s)*(X-z)
   G=sm*Q(z)/(a*b*kap*A(z))
   B=Q*(fl+fr)-P*fl*fr+ll*rr*H
   O=X*(X-1)*(X-a)*(X-d)
   MR=M_at(C,O*Q)
   m=[]
   for x,f in [(a,-a*a/2),(d,-b*b/(2*kap))]:
      T0=Q(x)-f*P(x)
      T1=B(x)-f*Q(x)
      W=(x-s)*MR(x)-rho*Q(s)
      m.append(f*T1*W-G*lam*(x-s)*x*(x-1)*T0)
   return m

def main():
    global MM
    beg=monotonic()
    fi,n,dd,right,G,derivative_det=read()
    F57=MM=monic(P(fi))
    # Verify the primitive remainder's exact candidate independently by
    # homogeneous substitution. No b-adic scout or cached expression.
    assert n.degree()==dd.degree()==92 and dd.gcd(fi).degree()==0
    for i,L in enumerate([*right,*G,derivative_det]):
       B0=Bp(L)
       ans=sum((c*n**j*dd**(len(B0)-1-j) for j,c in enumerate(B0)),Z())
       assert (ans.gcd(fi).degree()==57)==(i<3)
    print('exact width field by homogeneous verification',n.degree(),dd.degree(),flush=True)
    qa,gs,_,_=exact_system(KP,K(P([0,1])),K(P(n))/K(P(dd)),monotonic())
    # Optional exact rank-loss classification. The modular test below
    # already covers its entire residue even without assuming true loss.
    L0,L1=qa[0],qa[1]
    while not L1.is_zero() and L1.degree()>1: L0,L1=L1,prem(L0,L1)
    assert L1.degree()==1
    A,B=-L1[0],L1[1]
    def clears(pol):
        return sum((v*A**j*B**(pol.degree()-j) for j,v in enumerate(pol.coeffs())),K())
    assert all(clears(q).is_zero() for q in qa)
    assert all(not clears(q).is_zero() for q in gs)
    print('exact single linear cofactor-loss factor, distinct from every slope and D8',flush=True)

    p=61;C,a,b,red,ev,spec=residue(p,48,47)
    assert good_A(F57,p,48)==28
    aa,bb,cc=map(spec,right)
    assert [u.degree() for u in (aa,bb,cc)]==[6,10,20]
    assert aa.derivative()(b)==9 and aa.gcd(bb).gcd(cc)==C([14,1])
    assert [int(ev(g)) for g in G]==[48,47,33,36,52,53,56,17,19,58,26,33,13]
    assert ev(derivative_det)==17
    assert C([red(v) for v in P(dd).coeffs()])(a)!=0
    M,qq,guards,D8,l0,l1,r0,r1,s,z,sm,M0,ALT,TR=eta_data(C,a,b)
    assert [int(v) for v in (s,z,M[18])]==[53,21,53]
    T=C.gen();sl=[l0,l1,r0,r1]
    assert sorted(int(-g[0]/g[1]) for g in sl)==[3,6,13,38]
    D=product([q*q for q in sl])
    R,rm=divmod(M,D)
    assert rm.is_zero() and R.degree()==10
    f=C([17,54,37,5,25,22,1])
    assert [(u.degree(),v) for u,v in f.factor()[1]]==[(6,1)]
    assert R==R[10]*(T-9)**4*f
    print('full-degree quotient after the four exact slope squares',R,
          'whole factor degrees',[(g.degree(),m) for g,m in R.factor()[1]],flush=True)

    # All Frobenius conjugates are covered by evaluation at the abstract
    # root of the irreducible sextic, with the same unit denominators.
    FF=flint.fq_default_ctx(modulus=f)
    FC=flint.fq_default_poly_ctx(FF)
    def sp(v):
        return FF([int(t) for t in v.coeffs()]) if hasattr(v,'coeffs') else FF(int(v))
    qa=FC([sp(q) for q in qq])
    assert not qa.is_zero()
    a0,b0,s0,z0,sm0=map(sp,[a,b,s,z,sm])
    rho=s0*(1-s0)*(s0-a0)*(s0-(1-b0))/sp(D8)
    marks=ordinary(FC,a0,b0,qa,rho,*map(sp,sl),s0,z0,sm0)
    assert marks==[FF([34,13,58,13,40,55]),FF([50,2,25,35,25,42])]
    print('complete sextic paid ordinary plateau failures',*[str(v) for v in marks],flush=True)

    # Whole linear residue. Check the alternate temporal rank 4 and
    # first pool directly; do not assume any true chart has lost rank.
    eta=C([9])[0]
    assert D8(eta)!=0 and all(q(eta)!=0 for q in sl)
    assert all(q(eta)==0 for q in qq)
    rows=[[c(eta) for c in row] for row in M0+[ALT]]
    cofac=[(-1)**j*detn([row[:j]+row[j+1:] for row in rows]) for j in range(5)]
    assert list(map(int,cofac))==[52,21,3,25,48]
    Q=C(cofac);assert Q(0)!=0 and Q(1)!=0
    u=interpret(C,a,inv_shape(C,a,(l0(eta),l1(eta)),Q))
    v=interpret(C,b,inv_shape(C,b,(r0(eta),r1(eta)),Q(1-C.gen())))
    assert u is not None and v is not None
    L,RR=u[1],v[1]
    mark=L[0]*RR[1]+L[1]*(RR[0]+RR[1])
    assert mark==45
    print('complete linear residue: alternate cofactor',cofac,'first-pool projectivity',int(mark),flush=True)
    print('seconds',monotonic()-beg,flush=True)
if __name__=='__main__':
    main()
