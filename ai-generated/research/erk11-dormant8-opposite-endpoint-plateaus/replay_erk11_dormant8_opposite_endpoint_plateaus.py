#!/usr/bin/env python3
"""The two opposite-endpoint plateau corners, dormant 8 / active 9. Requires python-flint 0.9.0."""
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

def slice_model(C,a,b):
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

    x=a if a==1 else d
    Q= X*(X-1)*(X-a)*(X-d)
    Qn,R=divmod(Q,X-x);assert R.is_zero()
    ON=[(x-s)*it(Qn,j)-rho*s**j for j in range(5)]
    live=[a,b,a-d,H,J,I1-s*I0,s-z,s,1-s,s-a,s-d,z-a,z-d,
          r0,r1,l0,l1,AR,D8,AL]
    return M,[A1,A2,TR,TV,ON],live
def det5(A):
    A=[r[:] for r in A]
    z=0;fac=P([1])
    for i in range(4):
       j=next((j for j in range(i,5) if not A[j][i].is_zero()),None)
       if j is None:return P()
       if j!=i:A[j],A[i]=A[i],A[j];z+=1
       q=A[i][i]
       for j in range(i+1,5):
          for k in range(i+1,5):
            A[j][k],r=divmod(A[j][k]*q-A[j][i]*A[i][k],fac)
            assert r.is_zero()
       fac=q
    return (-1)**z*A[4][4]


def check_slice(i):
    from time import monotonic
    start=monotonic()
    f=K(P([0,1])); a,b=(K(1),f) if i==0 else (f,K(1))
    M,T,G=slice_model(KP,a,b)
    rows=[]
    for row in M+T:
       h=reduce(lambda a,b:(a*b)//a.gcd(b),[x.d for x in row])
       rows.append([x.n*(h//x.d) for x in row])
    expected=[[25,23,23,65,58,40,48,27],[29,27,27,73,62,48,54,31]][i]
    assert [max(x.degree() for x in r) for r in rows]==expected
    ids=[(0,1,2,3,7),(0,1,2,4,7)]
    d0,d1=[det5([rows[j] for j in ix]) for ix in ids]
    assert [d0.degree(),d1.degree()]==[[163,156],[187,176]][i]
    h=d0.gcd(d1)
    for g in G:
        while h.degree()>0:
           q=h.gcd(g.n)
           if q.degree()==0:break
           h=h//q
    gg=[(monic(x),e) for x,e in h.factor()[1]]
    assert [(t.degree(),m) for t,m in gg]==[[(28,1)],[(32,1)]][i]
    F0=gg[0][0]

    p,x,expected_der=[(19,16,5),(17,14,14)][i]
    C=flint.fmpz_mod_poly_ctx(p)
    r=lambda q:int(q.numerator)*pow(int(q.denominator),-1,p)%p
    t=C([x])[0]
    af,bf=(C([1])[0],t) if i==0 else (t,C([1])[0])
    red=lambda v:C([r(x) for x in v.coeffs()])
    ff=red(F0)
    assert ff.degree()==F0.degree() and ff(t)==0 and int(ff.derivative()(t))==expected_der
    assert all(red(x.n)(t)!=0 and red(x.d)(t)!=0 for x in G)
    MF,SF,data=model(C,af,bf)
    q=cof(C,MF+[SF[0]])
    qv,pm,pn,value=([4,5,9,16,15],[16,3],[10,3],11) if i==0 else ([8,9,2,9],[16,11],[12,15],10)
    assert list(map(int,q.coeffs()))==qv and q(0)!=0 and q(1)!=0
    l0,l1,r0,r1=data[7:11]
    _,PL=interpret(C,af,inv_shape(C,af,(l0,l1),q))
    _,PR=interpret(C,bf,inv_shape(C,bf,(r0,r1),q(1-C.gen())))
    assert list(map(int,PL.coeffs()))==pm and list(map(int,PR.coeffs()))==pn
    det=PL[0]*PR[1]+PL[1]*(PR[0]+PR[1])
    assert int(det)==value!=0
    print('corner', ['a=1','b=1'][i],'exact determinant degrees',[d0.degree(),d1.degree()],
          'whole post-saturation width factor degree',F0.degree(),
          'unit place (p,width,derivative)',(p,x,expected_der),
          'Q',qv,'P lines',pm,pn,'projectivity',value,'seconds',monotonic()-start,flush=True)
if __name__=='__main__':
    check_slice(0)
    check_slice(1)
