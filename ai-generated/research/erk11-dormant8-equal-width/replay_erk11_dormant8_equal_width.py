#!/usr/bin/env python3
"""The equal oriented widths, dormant 8 / active 9. Requires python-flint 0.9.0."""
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

def detn(M):
    d=len(M)
    return sum(((-1)**sum(i>j for h,i in enumerate(ids) for j in ids[h+1:])*
        product([row[x] for row,x in zip(M,ids)]) for ids in permutations(range(d))),M[0][0]*0)

def product(xs):
    z=1
    for x in xs:z=z*x
    return z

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

def is_unit(x):return x!=0

def model(C,a,b):
    X=C.gen();Y=1-X;ze=C([0])[0];un=C([1])[0];d=1-b
    W=X**2*(X-a)**2;V=(1-X)**2*(X-d)**2
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    P=ip(W);Q=it(V)-ip(V)
    H=it(P*V);CL=it(X*P*V);CR=it(X*W*Q);J=it(P*Q)
    I0,I1,I2=(it(W*V,i) for i in range(3))
    s=CR/H;z=(I2-s*I1)/(I1-s*I0);Yz=1-z
    assert all(q!=0 for q in [a,b,a-d,s,1-s,s-a,s-d,z-a,z-d,z-s,J])
    def dt(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),ze)
    D0=[un]+[ze]*4;Da=[(i+1)*a**i for i in range(5)]
    E0=[un]*5;Ed=[d**i-b*i*d**(i-1) if i else un for i in range(5)]
    LA=[a**(i+1) for i in range(5)]
    RD=[b*d**i for i in range(5)];RS=[(1-s)*s**i for i in range(5)]
    L8=[s**(i+1)-P(s)*a**(i+1)/P(a) for i in range(5)]
    r0,r1=dt(L8,E0),dt(L8,Ed)
    R11=[r0*w-r1*v for w,v in zip(Ed,E0)]
    l0,l1=dt(D0,R11),dt(Da,R11)
    L7=[l0*w-l1*v for w,v in zip(Da,D0)]
    assert all(is_unit(x) for x in [r0,r1,l0,l1]), 'live slope'
    AL=dt(LA,R11)
    AR,BR=dt(L7,RD),dt(L7,RS)
    assert AR !=0,'live weight port'
    eta=-BR/AR
    R8=[x+eta*y for x,y in zip(RS,RD)]
    D8=dt(L8,R8)
    assert D8 !=0,'live dormant diagonal'
    A_q=X*(1-X)*(X-a)*(X-d);rho=A_q(s)/D8
    M=[[it(A_q,i+j)-rho*s**(i+j) for j in range(5)] for i in range(3)]
    S0=AL*dt(D0,R8)-l0*dt(LA,R8)
    S1=AR*r0-dt(L7,E0)*dt(L8,RD)
    A1=[];A2=[];TR=[];TV=[]
    v=1-s;fl=s*s*(a-s)/a;fr=v*v*(s-d)/b
    ez=[]
    for i in range(5):
       p0,rem=divmod(Y*X**i-Q*b*d**i/Q(d),Y*(Y-b))
       assert rem.is_zero()
       ez.append(p0(z))
    ey=dt(L8,ez);ey0=dt(L7,ez)
    r70,r71=dt(L7,E0),dt(L7,Ed)
    for k in range(5):
       ALk=(a-s)*l1*(un if k==0 else ze)-l0*s*a**k
       ARk=(s-d)*r1-(1-s)*r0*d**k
       A1.append(a*l1*S0*fl*s**k-s*D8*AL*ALk)
       A2.append(b*r1*S1*fr*s**k-v*D8*AR*ARk)
       TR.append(ey*((b-Yz)*r1-Yz*r0*d**k)+r0*r1*z**k)
       TV.append(ey0*((b-Yz)*r71-Yz*r70*d**k)+r70*r71*z**k)
    return M,[A1,A2,TR,TV],(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,r70,r71,I1-s*I0)

def cof(C,mu):
    return C([(-1)**j*detn([row[:j]+row[j+1:] for row in mu]) for j in range(5)])

def rref(rr):
    rr=[r[:] for r in rr]
    piv=[]
    for j in range(len(rr[0])):
       k=next((i for i in range(len(piv),len(rr)) if rr[i][j]!=0),None)
       if k is None:continue
       i=len(piv);rr[i],rr[k]=rr[k],rr[i]
       pp=rr[i][j];rr[i]=[u/pp for u in rr[i]]
       for k in range(len(rr)):
          if k==i:continue
          rr[k]=[a-rr[k][j]*b for a,b in zip(rr[k],rr[i])]
       piv.append(j)
    return piv,rr


from functools import reduce
class K:
    __slots__=('n','d')
    def __init__(self,n=0,d=1,red=True):
        if not isinstance(n,P):n=P([n])
        if not isinstance(d,P):d=P([d])
        assert not d.is_zero()
        if n.is_zero(): d=P([1])
        elif red and d.degree()>0:
            g=n.gcd(d)
            if g.degree()>0:n,d=n//g,d//g
        c=d[d.degree()]; n,d=n/c,d/c
        self.n,self.d=n,d
    @staticmethod
    def to(x):return x if isinstance(x,K) else K(x)
    def is_zero(self):return self.n.is_zero()
    def __eq__(self,x):return (self-K.to(x)).is_zero()
    def __neg__(self):return K(-self.n,self.d,False)
    def __add__(self,x):
        if isinstance(x,KP):return NotImplemented
        x=K.to(x)
        g=self.d.gcd(x.d)
        dl,dr=self.d//g,x.d//g
        return K(self.n*dr+x.n*dl,dl*x.d)
    __radd__=__add__
    def __sub__(self,x):
        if isinstance(x,KP):return NotImplemented
        return self+-K.to(x)
    def __rsub__(self,x):return K.to(x)+(-self)
    def __mul__(self,x):
        if isinstance(x,KP):return NotImplemented
        x=K.to(x)
        g=self.n.gcd(x.d);h=x.n.gcd(self.d)
        return K((self.n//g)*(x.n//h),(self.d//h)*(x.d//g),False)
    __rmul__=__mul__
    def __truediv__(self,x):
        if isinstance(x,KP):return NotImplemented
        x=K.to(x);return self*K(x.d,x.n,False)
    def __rtruediv__(self,x):return K.to(x)/self
    def __pow__(self,n):
        if n<0:return (1/self)**(-n)
        if n==0:return K(1)
        return K(self.n**n,self.d**n,False)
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


from math import comb
def simp(M):
    rr=[]
    for row in M:
        h=reduce(lambda a,b:(a*b)//a.gcd(b),[x.d for x in row])
        rr.append([x.n*(h//x.d) for x in row])
    return rr
def det4(A):
    A=[r[:] for r in A]
    z=0;fac=P([1])
    for i in range(3):
       j=next((j for j in range(i,4) if not A[j][i].is_zero()),None)
       if j is None:return P()
       if j!=i:A[j],A[i]=A[i],A[j];z+=1
       q=A[i][i]
       for j in range(i+1,4):
          for k in range(i+1,4):
            A[j][k],r=divmod(A[j][k]*q-A[j][i]*A[i][k],fac)
            assert r.is_zero()
       fac=q
    return (-1)**z*A[3][3]
def cofa(M):
    return [(-1)**j*det4([row[:j]+row[j+1:] for row in M]) for j in range(5)]
def strip(P,G):
    rm=[]
    for g in G:
       if g.is_zero():continue
       while P.degree()>0:
           h=P.gcd(g)
           if h.degree()==0:break
           rm.append(h.degree());P=P//h
    return P,rm
def raw(x,w,u0,u1):
    h=w/2
    def v(y):
       return sum(q*y**i for i,q in enumerate(x))
    vU=8*u0*u1*v(h);vW=w**3*u0*u1*x[4]
    vT=2*(u0*v(w)+u1*x[0]);vB=-2*w*u1*x[0]
    vA=w**3*u0*u1*(x[3]+3*w*x[4]/2)+vU+(u0-u1)*vT
    A=vT*vA-vW*vB
    return vU*vB-h*A,A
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
    from time import monotonic
    beg=monotonic()
    x=K(P([0,1]))
    M,T,info=model(KP,x,x)
    s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm=info
    g=[x,x+x-1,s,z-s,z-x,z-(1-x),1-s,s-x,s-(1-x),sm,D8,AL,AR,l0,l1,r0,r1]
    G=[u.n for u in g]+[s.d,z.d]
    rows=simp(M+T)
    assert [max(t.degree() for t in r) for r in rows]==[54,50,50,136,118,88,100]
    hh=[]; ff=[]
    for i in (3,4):
        v=cofa(rows[:3]+[rows[i]])
        h=reduce(lambda a,b:a.gcd(b),v)
        assert not h.is_zero()
        hh.append(h)
        q=[K(t//h) for t in v]
        qr=[sum((-1)**j*comb(k,j)*q[k] for k in range(j,5)) for j in range(5)]
        L,R=raw(q,x,l0,l1),raw(qr,x,r0,r1)
        term=L[0]*R[1]+L[1]*(R[0]+R[1])
        f=monic(strip(term.n,G)[0]); ff.append(f)
    assert [h.degree() for h in hh]==[236,218]
    assert strip(hh[0],G)[0].degree()==39
    assert strip(hh[0].gcd(hh[1]),G)[0].degree()==0
    assert ff[0]==ff[1] and [(f.degree(),m) for f,m in ff[0].factor()[1]]==[(182,1)]
    print('two actual cofactors have no simultaneous loss after width-only saturation;',
          'common exact normalized projectivity degree',ff[0].degree(),flush=True)

    C,a,b,red,ev,spec=residue(29,26,26)
    redp=lambda v:C([red(t) for t in v.coeffs()])
    f=redp(ff[0])
    assert f.degree()==182 and f(a)==0 and f.derivative()(a)==22
    assert [int(redp(h)(a)) for h in G]==[26,22,15,13,10,3,18,27,28,27,21,19,24,6,24,21,13,4,1]
    M,T,info=model(C,a,b)
    s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm=info
    assert list(map(int,info[:5]))==[11,7,2,25,4]
    Q=cof(C,M+[T[0]])
    assert list(map(int,Q.coeffs()))==[27,20,23,8,3]
    tL,L=interpret(C,a,inv_shape(C,a,(l0,l1),Q))
    tR,R=interpret(C,b,inv_shape(C,b,(r0,r1),Q(1-C.gen())))
    assert int(tL)==15 and int(tR)==26
    assert list(map(int,L.coeffs()))==[19,23] and list(map(int,R.coeffs()))==[7,1]
    assert L[0]*R[1]+L[1]*(R[0]+R[1])==0
    m=list(map(int,ordinary(C,a,b,Q,rho,l0,l1,r0,r1,s,z,sm)))
    assert m==[7,25]
    print('whole p29 simple field place width26 derivative22; both actual ordinary marks',m,
          'seconds',monotonic()-beg,flush=True)
if __name__=='__main__':main()
