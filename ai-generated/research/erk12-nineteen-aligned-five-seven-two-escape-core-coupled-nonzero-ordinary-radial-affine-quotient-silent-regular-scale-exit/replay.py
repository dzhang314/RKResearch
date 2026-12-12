from flint import fmpz_poly as ZZ
from itertools import zip_longest
from hashlib import sha256
zero=ZZ([]); one=ZZ([1]); T=ZZ([0,1])
C=4752*T**5-5280*T**4+1800*T**3-240*T**2+1
C0,C1,C2=2112*T**5,4*C,40*T-3
def gnorm(a,d):
 if d==0: raise ZeroDivisionError
 if a==(zero,zero,zero):return a,one
 g=d
 for ai in a:
  if ai!=0:g=g.gcd(ai)
 if d.leading_coefficient()<0:g=-g
 return (tuple(ai/g for ai in a),d/g) if g!=1 else (a,d)
guards={}
class E:
 def __init__(self,a=0,d=1):
  if isinstance(a,E):self.a,self.d=a.a,a.d;return
  if isinstance(a,(int,ZZ)):a=(ZZ(a) if isinstance(a,int) else a,zero,zero)
  self.a,self.d=gnorm(a,ZZ(d) if isinstance(d,int) else d)
 def __add__(self,b):
  if isinstance(b,P):return NotImplemented
  b=E(b)
  if self.d==b.d:return E(tuple(x+y for x,y in zip(self.a,b.a)),self.d)
  g=self.d.gcd(b.d)
  u,v=self.d/g,b.d/g
  return E(tuple(x*v+y*u for x,y in zip(self.a,b.a)),self.d*v)
 __radd__=__add__
 def __neg__(self):return E(tuple(-x for x in self.a),self.d)
 def __sub__(self,b):
  if isinstance(b,P):return NotImplemented
  return self+(-E(b))
 def __rsub__(self,b):return E(b)+(-self)
 def __mul__(self,b):
  if isinstance(b,P):return NotImplemented
  b=E(b)
  if not self or not b:return E()
  a0,a1,a2=self.a; b0,b1,b2=b.a
  v0=a0*b0;v1=a0*b1+a1*b0;v2=a0*b2+a1*b1+a2*b0
  v4=a2*b2;v3=a1*b2+a2*b1+C2*v4
  return E((v0+C0*v3, v1+C1*v3+C0*v4, v2+C2*v3+C1*v4),self.d*b.d)
 __rmul__=__mul__
 def mulnum(self):
  a,b,c=self.a
  h=(C0*c,a+C1*c,b+C2*c)
  k=(C0*h[2],h[0]+C1*h[2],h[1]+C2*h[2])
  return self.a,h,k
 def ndet(self):
  (a,d,g),(b,e,h),(c,f,i)=self.mulnum()
  return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
 def norm(self):
  return E(self.ndet(),self.d**3)
 def inv(self,guard=None):
  (a,d,g),(b,e,h),(c,f,i)=self.mulnum()
  A=(e*i-f*h,f*g-d*i,d*h-e*g)
  det=a*A[0]+b*A[1]+c*A[2]
  if det==0: raise ZeroDivisionError
  if guard is not None: guards[guard]=E(det,self.d**3)
  return E(tuple(x*self.d for x in A),det)
 def __truediv__(self,b):return self*E(b).inv()
 def __rtruediv__(self,b):return E(b)*self.inv()
 def __bool__(self):return self.a!=(zero,zero,zero)
 def __eq__(self,b):return not (self-E(b))
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  r=E(1);s=self
  while n:
   if n%2:r=r*s
   n//=2
   if n:s=s*s
  return r
 def summary(self):
  return [x.degree() for x in self.a],self.d.degree(),max((abs(int(z)).bit_length()for a in self.a for z in a.coeffs()),default=0)
class P:
 def __init__(self,a=0):
  if isinstance(a,P): self.a=a.a;return
  if isinstance(a,(int,ZZ,E)): a=[a]
  a=[E(x) for x in a]
  while a and not a[-1]:a.pop()
  self.a=a
 def __getitem__(self,i):return self.a[i] if i<len(self.a) else E(0)
 def __add__(self,b):
  b=P(b)
  return P(x+y for x,y in zip_longest(self.a,b.a,fillvalue=E()))
 __radd__=__add__
 def __neg__(self):return P(-x for x in self.a)
 def __sub__(self,b):return self+(-P(b))
 def __rsub__(self,b):return P(b)+(-self)
 def __mul__(self,b):
  b=P(b)
  if not self or not b:return P()
  a=[E() for i in range(len(self.a)+len(b.a)-1)]
  for i,x in enumerate(self.a):
   for j,y in enumerate(b.a):a[i+j]+=x*y
  return P(a)
 __rmul__=__mul__
 def __truediv__(self,b):
  bi=E(b).inv()
  return P(x*bi for x in self.a)
 def __pow__(self,n):
  r=P(1);s=self
  while n:
   if n%2:r=r*s
   n//=2
   if n:s=s*s
  return r
 def deg(self):return len(self.a)-1
 def __bool__(self):return self.deg()>=0
 def __eq__(self,b):return not(self-P(b))
 def __divmod__(self,b):
  n=self.deg()-b.deg()
  if n<0:return P(),self
  a=self.a[:];q=[E(0)]*(n+1);j=b.deg();lead=b[j]
  li=lead.inv() if lead!=1 else E(1)
  for i in range(n,-1,-1):
   c=a[i+j]*li;q[i]=c
   for k in range(j+1): a[i+k]-=c*b[k]
  assert all(not x for x in a[j:])
  return P(q),P(a[:j])
 def __mod__(self,b):return divmod(self,b)[1]
 def __call__(self,r):
  a=E()
  for c in reversed(self.a):a=a*r+c
  return a
 def div(self,b):
  q,r=divmod(self,b)
  assert not r
  return q
 def summary(self):
  return self.deg(),[c.summary() for c in self.a]
def quadnorm(f,g): # Res_X(f,g) for monic quadratic f
 assert f.deg()==2 and f[2]==1
 b,c=f[1],f[0]
 g=g%f;g0,g1=g[0],g[1]
 return g0*g0-b*g0*g1+c*g1*g1
def build():
 t=E(T);u=E((zero,one,zero))/2;r=u.inv('r reciprocal')
 assert r*u==1
 d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 A=d5(2*t);Ai=A.inv('A');B=d5(t)
 rho=(16*B-5*A)*Ai/3;a=-2112*t**5*Ai
 j=u/(264*t**5);ji=j.inv('j')
 e=j*(20*t-E(3)/2-u);xi=(e-2)*ji;gamma=20-8*e+3*j
 X=P([0,1]);Q=X**2-e*X+j;Q2=Q(E(2));Q2i=Q2.inv('Q2')
 f=X**2*(2-X);D=-3*(X-rho);J1=a*(X-r)
 p=-4*d5(t*X)*Ai/3
 m=E(1)/3+(A+4*B)*Ai*(X-2)/3
 N=(12*p+X**3*(3*X**2-15*X+20)).div(X-2)
 assert N-f*D==(X-1)*Q*J1
 N(rho).inv('uncanceled original pole')
 alpha=12*rho-gamma*a-12*(2+r); beta=gamma*a*r+24*r
 assert alpha*r+beta==12*r*(rho-r)
 pi=r*(beta+2*alpha)*(alpha+xi*beta).inv('second secant')
 pii=pi.inv('pi')
 sm=2+xi*pi
 TT=X**2-sm*X+pi
 ai=a.inv('a')
 lm=(6*(2-rho)*ai+(2-r)*gamma/4)*j*pii*Q2i-3*ai
 assert (pi-2*r)*lm==-3*pi*ai-r*gamma/4
 assert TT(E(2))==pi*Q2/j
 assert X*D-J1*(lm*(X-2)+gamma/4)==(-3-a*lm)*TT
 RF=1-3*j*pii/2
 lp=Q2*(2*lm-2*RF/3-3*e+3*j/2+E(14)/3).inv('sum calibration')
 l0=lp*RF
 L1=(4*lm/5-l0)*(X-2)+(gamma+2-e)/5
 MP=E(4)/5*(X-1)-lp*(X-2)
 LL=L1-RF*MP
 qv=((3*X-7)*Q2+Q).div(X-2)
 kv=(14-3*X**2-3*X)/12+(X-1)*qv*Q2i/3
 bracket=4*lp*X**2*D*Q2i-(2*X*(X-2)+12*lp*kv)*J1
 LS=bracket.div(TT)
 assert LS.deg()<=1
 B10=3*j*(4*lp*X**2*Q2i+J1*MP)+pi*LL*LS
 DG=3*j*TT+pi*D*LL
 UG=pi*LL*(X-1)*Q*J1
 V=f*DG+UG

 # add inversion guards, none at new tenth
 DG(E(1)).inv('Dg at 1');quadnorm(Q,DG).inv('Dg at Q')
 quadnorm(TT,DG).inv('Dg at T')
 B10=B10*B10[2].inv('tenth leader')
 R0=f-4*(X-1)*Q*Q2i
 RR1=(-3*X/2)*(3*X-7)+Q*(-3*Q2i+(E(15)/2+3*(4-e)*Q2i)*Q2i*(X-2))
 R1=(X-1)*RR1.div(3*(X-2))
 Ru=(X-1)*(3*X-7+Q*Q2i)/3
 L1=-3*X/2;L2=X-2
 # use polynomial remainders before any large expansion
 nn=N%TT;dd=D%TT;pp=p%TT;mm=m%TT
 CC=(nn*(nn-dd*(R0%TT)))%TT
 MM1=(nn*dd*(R1%TT)+(L1%TT)*dd*(pp*dd-mm*nn))%TT
 MM2=(nn*dd*(Ru%TT)+(L2%TT)*dd*(pp*dd-mm*nn))%TT
 detS=MM1[0]*MM2[1]-MM1[1]*MM2[0]
 detSi=detS.inv('old square recovery')
 k=(CC[0]*MM2[1]-CC[1]*MM2[0])*detSi
 u=(MM1[0]*CC[1]-MM1[1]*CC[0])*detSi

 R=R0+k*R1+u*Ru;q=k*L1+u*L2
 gate=V*V-V*DG*R-q*DG*(p*DG-m*V)
 gate2=gate.div((X-1)*Q*TT)
 assert gate2.deg()==5
 N0=quadnorm(B10,gate2).norm()

 Cp=2*X*(X-2)+12*lp*kv+D*MP
 Vp=f*Cp+(X-1)*Q*(4*lp*X**2*Q2i+J1*MP)
 Upo=Vp*Vp-Vp*Cp*R-q*Cp*(p*Cp-m*Vp)
 Up=Upo.div((X-1)*Q*TT)
 assert Up.deg()==5
 NP=quadnorm(B10,Up).norm()

 both=N0.a[0].gcd(NP.a[0])

 collision={}
 for title,gc in [('DG', DG),('r',X-r),('0',X),('2',X-2),('old',(X-1)*Q*TT)]:
  gc0=quadnorm(B10,gc).norm()
  collision[title]=gc0
  assert both.gcd(gc0.a[0]).degree()==0

 guard=one
 for g,z in guards.items():
  assert z.a[1]==0 and z.a[2]==0

  guard=guard*z.a[0]/guard.gcd(z.a[0])
  guard=guard*z.d/guard.gcd(z.d)

 return locals()

from flint import nmod_poly

def pp(f):
 return f/(f.content() if f.leading_coefficient()>0 else -f.content())
def sf(f):return pp(f/f.gcd(f.derivative()))
def signature(f):
 return sha256(','.join(str(a)for a in f.coeffs()).encode()).hexdigest()
def powers(f):
 return sorted((g.degree(),n)for g,n in f.factor()[1])
K=build()
CH=pp(K['both']);G=sf(K['guard'])
N0,NP=K['N0'],K['NP']
assert (N0.a[0].degree(),N0.d.degree(),NP.a[0].degree(),NP.d.degree())==(371,425,457,471)
assert powers(N0.a[0])==[(35,2),(301,1)]
Z35=pp(sf(N0.a[0])/CH)
assert Z35.degree()==35
assert pp(sf(N0.a[0]).gcd(K['collision']['DG'].a[0]))==Z35
assert CH.degree()==301 and powers(CH)==[(301,1)]
assert CH.gcd(G).degree()==0
for h in [N0,NP,*K['collision'].values()]:
 assert divmod(G,sf(h.d))[1]==0
print('two norm degree pairs: 371/425 and 457/471; common irreducible degree 301')
print('primitive regular hash:',signature(CH))
print('removed singular pivot degree 35; regular field excludes Dg=0 and old,0,2,r clock coincidences')
GF=sorted((pp(g) for g,n in G.factor()[1]),key=lambda g:(g.degree(),signature(g)))
coarse=[g.degree()for g in GF]
assert G.degree()==472
print('squarefree exceptional degree:',G.degree(),'; factor degrees:',coarse)
print('primitive exceptional hash:',signature(G))
for name,g in guards.items():
 print('  guard',name,': numerator/denominator factors', [d for d,m in powers(g.a[0])], '/',[d for d,m in powers(g.d)])
print('squarefree guard ledger (degree, polynomial hash prefix, source positions):')
for g in GF:
 src=[str(i+1)+('n' if divmod(v.a[0],g)[1]==0 else 'd')
      for i,(n,v) in enumerate(guards.items()) if divmod(v.a[0]*v.d,g)[1]==0]
 assert src
 print(' ',g.degree(),signature(g)[:12],','.join(src))
def rp(f,n):
 return nmod_poly([int(c)%n for c in f.coeffs()],n)
def eq(t0,r,p):
 def e(c):
  w=2*pow(int(r),-1,p)%p
  assert c.d(t0)%p!=0
  return int(sum(c.a[i](t0)*w**i for i in range(3)) %p)*pow(int(c.d(t0)%p),-1,p)%p
 def q(pol):return nmod_poly([e(c) for c in pol.a],p)
 return e,q



from flint import fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,combinations
from functools import reduce
def f(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
def old(S,L):
 a1=F(1);a2=F(2);n=F(-4)
 nodes=[(a1,a1),(a2,n),(a2,F(0)),(S,f(S)),(L,f(L))]
 ww=[F(0),F(0),-F(4)/3,wh(S),wh(L)]
 V=[bb(*r) for r in nodes]
 M=[[a[i] for a in V]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]!=0); M[i],M[k]=M[k],M[i]
  us=M[i][i]; M[i]=[a/us for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 M=[r[5:]for r in M]
 fit=lambda L:[sum((L[i]*M[i][j]for i in range(5)),F(0))for j in range(5)]
 drv=fit([(a-1)*b for a,b in nodes])
 assert dot(drv,gg(X,X))==W(X,X) and dot(drv,gg(X,X**2))==W(X,X**2)
 Dt=lambda x,v:(x-1)*v-dot(drv,bb(x,v))
 L0=[F(-1),F(3),F(0)]
 tt=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 ss=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 Fs=[fit([a**5 for a,b in nodes]),fit([a*a*b for a,b in nodes]),fit(ww)]
 nodes=[nodes[i] for i in (0,1,3,4)];ww=[ww[i] for i in (0,1,3,4)]
 def interp(xs,ys):
  y=zero
  for a,b in zip(xs,ys):
   z=Z(b)
   for u in xs:
    if u!=a:z=z*(X-u)/(a-u)
   y+=z
  return y
 a,b,c=(X for i in range(3))
 Gs=interp([a for a,v in nodes],[(a-2)*w/v for (a,v),w in zip(nodes,ww)])
 K0=(X-2)*W(X,F(0));K1=(X-2)*(W(X,F(1))-W(X,F(0)))-Gs
 AA=[]; BB=[]; EE=[]; FF=[]
 for i in range(3):
  fi=Fs[i]
  PL=interp([a for a,v in nodes],[(dot(fi,gg(a,v))[0]-ss[i](a)-L0[i]*w)/v for (a,v),w in zip(nodes,ww)])
  base=lambda v:dot(fi,gg(X,v))-ss[i](X)-L0[i]*W(X,v)-v*PL
  fbase=lambda v:tt[i](X,v)-dot(fi,bb(X,v))-L0[i]*Dt(X,v)
  A=base(F(0));B=base(F(1))-A;E=fbase(F(0));G=fbase(F(1))-E
  AA.append(A);BB.append(B);EE.append(E);FF.append(G)
 e=EE[0]+f(X)*FF[0]
 assert e==X*(X-1)*(X-2)*(X-S)*(X-L)
 assert EE[1]+f(X)*FF[1]==-e and EE[2]+f(X)*FF[2]==0
 assert EE[0](0)+EE[1](0)==0 and FF[0](0)+FF[1](0)==2
 return K0,K1,AA,BB,EE,FF

def inverse(A):
 n=len(A);M=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
 for i in range(n):
  c=next((k for k in range(i,n) if M[k][i]!=0),None)
  if c is None:return None
  M[i],M[c]=M[c],M[i]
  u=M[i][i];M[i]=[j/u for j in M[i]]
  for c in range(n):
   if c!=i:
    u=M[c][i];M[c]=[p-u*q for p,q in zip(M[c],M[i])]
 return [q[n:]for q in M]
def solveMat(A,g):
 B=inverse(A)
 if B is None:return None
 return [sum((u*v for u,v in zip(r,g)),F(0))for r in B]
def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def solrows(A,x,idx):
 rows=[A[i]for i in idx]; n=len(rows)
 return solveMat([[u(x)for u in row[:n]]for row in rows],[-row[n](x)for row in rows])

from math import lcm

def set_ctx(p,ex):
 global F,Z,X,zero
 F=fq_default_ctx(p,ex,var='u'); Z=fq_default_poly_ctx(F); X=Z.gen(); zero=Z(0)

def setup(p,t0,rr):
 def special(c):
  ww=2*pow(rr,-1,p)%p
  den=int(c.d(t0)%p); assert den!=0
  return F(int(sum(c.a[i](t0)*ww**i for i in range(3))%p))*F(den).inverse()
 def pol(qq):return Z([special(c) for c in qq.a])
 return special,pol

def stage11(p,t0,rr,S0,L0,y0,z0,x0,ex,pre=False):
 # Build original grade-six and marker equations before the grade-seven audit.
 set_ctx(p,ex)
 t=F(t0);S,L,y,z,x10=map(F,[S0,L0,y0,z0,x0])
 sp,pol=setup(p,t0,rr)
 assert all(co.degree()>=0 for co in (pol(K['gate2']),pol(K['Up'])))
 assert all(pol(K[k])(x10)==0 for k in ('B10','gate2','Up'))
 Vv,Ww,Marker=pol(K['V']),pol(K['DG']),pol(K['p'])
 m=pol(K['m']);N,D=pol(K['N']),pol(K['D'])
 v10=Vv(x10)/Ww(x10)
 vy,vz=N(y)/D(y),N(z)/D(z)
 k,u=sp(K['k']),sp(K['u'])
 assert k+4!=0
 q,R3=pol(K['q']),pol(K['R'])
 wj=lambda x,v:Marker(x)-m(x)*v
 wy,wz,w10=wj(y,vy),wj(z,vz),wj(x10,v10)
 assert wy==W(y,vy) and wz==W(z,vz)
 delta=lambda x,v:5*(x-2)*(v-f(x))/4
 K0,K1,AA,BB,EE,FF=old(S,L)
 ell=[(a(y)+b(y)*vy)/(K0(y)+K1(y)*vy) for a,b in zip(AA,BB)]
 assert all(a(z)+b(z)*vz==l*(K0(z)+K1(z)*vz) for a,b,l in zip(AA,BB,ell))
 def ec(i,z,v,w):
  return EE[i](z)+FF[i](z)*v+int(i==2)*(w-W(z,v))-(X-2)*ell[i]*delta(z,v)
 def grd6(don,scale=False):
  ss=[]
  for i,l in enumerate(ell):
   BB0,AA0=BB[i]-l*K1,AA[i]-l*K0
   if scale:
    BB0,br=divmod(BB0,X-2); AA0,ar=divmod(AA0,X-2);assert br==0 and ar==0
   ss.append([BB0,*[ec(i,x,v,w) for x,v,w in don],AA0])
  ss.append([D if scale else (X-2)*D,*[Z(12*delta(x,v)) for x,v,w in don], -N if scale else -(X-2)*N])
  return ss
 def coeff(M,n=0):
  return det([row[:-1] if n==0 else [-row[-1],*row[1:-1]] for row in M])
 def solve_at(A,r0):
  return solveMat([[v(r0) for v in row[:-1]]for row in A],[-row[-1](r0)for row in A])
 th10=grd6([(y,vy,wy),(z,vz,wz)])
 sol=solve_at([th10[i] for i in (0,1,3)],x10)
 assert sol is not None
 assert sol[0]==v10
 assert all(dot([v(x10) for v in row[:-1]],sol)+row[-1](x10)==0 for row in th10)
 tau10=sol[1:]
 ts=[(y,vy,wy),(z,vz,wz),(x10,v10,w10)]
 odl=[F(1),S,L,y,z,x10]
 assert len(set(int(x)for x in odl))==6 and all(x!=2 for x in odl)
 a11=grd6(ts,True)
 dd,nn=coeff(a11),coeff(a11,1)
 fac=X-F(1)
 for xx in odl[1:]:fac*=X-xx
 assert dd.degree()==2 and nn.degree()==5 and dd.gcd(nn).degree()==0 and all(dd(xx)!=0 for xx in odl)
 sq=lambda v,d:v*v-v*d*R3-q*d*(Marker*d-m*v)
 s11=sq(nn,dd); c11,rm=divmod(s11,fac)
 assert rm==0
 assert c11.degree()==4 and c11.gcd(c11.derivative()).degree()==0
 if pre:
  assert ex==1
  return c11
 base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(S,f(S),wh(S)),(L,f(L),wh(L))]
 M=[[b[i]for b in [bb(x,v)for x,v,w in base]]for i in range(5)]
 IM=inverse(M);assert IM is not None
 def fit(fun):
  vals=[fun(x,v,w) for x,v,w in base]
  return [sum((vals[i]*IM[i][j]for i in range(5)),F(0))for j in range(5)]
 def phi(x):
  Tx=t*x
  return 132*Tx**7/7-330*Tx**6/6+300*Tx**5/5-120*Tx**4/4+20*Tx**3/3-Tx**2/2
 outs=[]
 for x11,m11 in c11.roots():
  assert m11==1
  assert x11!=2 and all(x11!=xx for xx in odl)
  sol11=solve_at(a11,x11)
  assert sol11 is not None
  v11=sol11[0];t11=[(x11-2)*v for v in sol11[1:]];w11=wj(x11,v11)
  don=[*ts,(x11,v11,w11)]
  assert W(x11,v11)+sum((v*delta(x,h) for (x,h,_),v in zip(ts,t11)),F(0))==w11
  assert sq(Z(v11),Z(1))(x11)==0
  nds=base+don
  nt=[[],[],[],[],[],[],[],tau10,t11]
  im7=[[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[phi(x)] for x,v,w in nds]
  assert inverse(im7) is not None
  A12=grd6(don)
  Wbase0=W(X,F(0));Wv=W(X,F(1))-Wbase0
  for idx,fn in enumerate([lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w]):
   ic=fit(fn);sig=lambda x:x**7/7 if idx==0 else x*0
   I0=dot(ic,gg(X,F(0)));IV=dot(ic,gg(X,F(1)))-I0
   dF=[(fn(xx,v,w)-dot(ic,bb(xx,v)))[0]for xx,v,w in don]
   vals=[I0(xx)+IV(xx)*v+sum((a*b for a,b in zip(taps,dF)),F(0))-sig(xx) for (xx,v,w),taps in zip(nds,nt)]
   vv=solveMat(im7,vals);assert vv is not None
   p4=Z(vv[:5]);q2=Z(vv[5:8]);ja=phi(X)*vv[8]
   A12.append([IV-p4-Wv*q2,*[v0-delta(xx,v)*q2 for (xx,v,w),v0 in zip(don,dF)],I0-sig(X)-Wbase0*q2-ja])
  rows=[a for i,a in enumerate(A12) if i!=4]
  mm=det(rows);cut=fac*(X-2)**2*(X-x11);res,rm=divmod(mm,cut)
  assert rm==0
  assert mm.degree()==11 and res.degree()==2
  # At old single labels an actual repeated clock would restore the old row.
  def fullrank(aa,xc):
   return any(solve_at(rows,xc) is not None for rows in combinations(aa,5))
  assert all(fullrank(A12,xx) for xx in (*odl,x11))
  Mr=A12[:5]; d12,n12=coeff(Mr),coeff(Mr,1)
  sh=sq(n12,d12)
  # The only residue collision is with the actual earlier eleventh.
  assert res.gcd(sh)==(X-x11)
  assert d12(x11)!=0 and sh.derivative()(x11)!=0
  outs.append(x11)
 assert len(outs)==4 and len(set(map(str,outs)))==4
 return len(outs)

def scout(p,t0,rr,S,L,y,z,x):
 h0=rp(CH,p); assert h0.degree()==301 and h0(t0)==0 and h0.derivative()(t0)!=0 and rp(G,p)(t0)!=0
 C0=4752*t0**5-5280*t0**4+1800*t0**3-240*t0**2+1
 hh=nmod_poly([2,3-40*t0,-2*C0,-528*t0**5],p)
 rs=hh.roots();assert len(rs)==3 and all(n==1 for r,n in rs)
 for r,n in rs:
  e,q=eq(t0,int(r),p); g=q(K['B10']).gcd(q(K['gate2'])).gcd(q(K['Up']))
  assert g==(nmod_poly([(-x)%p,1],p) if int(r)==rr else nmod_poly([1],p))
  if int(r)==rr:
   assert q(K['Q'])==nmod_poly([S*L%p,(-S-L)%p,1],p)
   assert q(K['TT'])==nmod_poly([y*z%p,(-y-z)%p,1],p)
 g=stage11(p,t0,rr,S,L,y,z,x,1,True)
 fac=g.factor()[1];deg=lcm(*(f.degree()for f,m in fac))
 assert deg==4 and [(f.degree(),m)for f,m in fac]==[(4,1)]
 print('good place (113,15): unique r=3 and x10=54, eleventh quartic irreducible')
 rr0=[]
 for ss,ll in [(S,L),(L,S)]:
  for yy,zz in [(y,z),(z,y)]:
   r=stage11(p,t0,rr,ss,ll,yy,zz,x,deg)
   rr0.append(r)
 assert rr0==[4]*4
 print('all 16 original twelfth cases: rank at old labels, sole simple square collision at eleventh')
scout(113,15,3,84,20,76,37,54)
