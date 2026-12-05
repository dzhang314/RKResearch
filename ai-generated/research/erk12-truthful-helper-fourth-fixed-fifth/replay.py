import sys
import sympy as S
from sympy.polys.matrices import DomainMatrix
from functools import lru_cache
from math import prod
F=S.Rational
rv,TT=S.symbols('r0 h')
E=S.QQ.frac_field(rv);R0,=E.gens;C=E.convert
z,o=E.zero,E.one
a0,b0,x0,y0=[F(3,5),F(1,5),F(2,5),F(1,3)]
q=F(-1)
a,b,x,y=map(C,[a0,b0,x0,y0])
def K(t):return t*(t-1)
J=lambda t:-(1-t)**2*(2*t+1)/6
JT=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
R=lambda t:t*t+C(q)*t+R0
W=lambda t:J5(t)/R(t)
D=lambda t:[(3*(1-t)**2-5*(1-t)+2)/2,9*(1-t)*t/2,3*(1-t)**2-2*(1-t)]
I=lambda t:[(1-t)**3/2-5*(1-t)**2/4+1-t,9*(1-t)**2/4-3*(1-t)**3/2,(1-t)**3-(1-t)**2]
dm=lambda M:DomainMatrix(M,(len(M),len(M[0])),E)
def sol(M,Y):return [p[0]for p in dm(M).inv().matmul(dm([[v]for v in Y])).to_list()]
dot=lambda a,b:sum((u*v for u,v in zip(a,b)),z)
lag=lambda t,ns,ws:sum((w*prod((t-s)/(u-s)for s in ns if s!=u)for u,w in zip(ns,ws)),z)
T=[a,b,x,y];B=[[z]*4 for _ in T]
k0=[K(t)for t in T];k1=[t*K(t)for t in T];k2=[3*(1-a)*K(a)]+[(1-t)**3 for t in T[1:]]
B[1][0]=J(b)/K(a);bu=dot(B[1],k1)-JT(b);bv=dot(B[1],k2)-(1-b)**4/4
rat=bv/bu
B[2][:2]=sol([k0[:2],[j-rat*g for j,g in zip(k2[:2],k1[:2])]],
           [J(x),(1-x)**4/4-rat*JT(x)])
xu=dot(B[2],k1)-JT(x)
ww=lambda t:W(t)*lag(t,[b,x],[bu/W(b),xu/W(x)])
mp=[k0,k1,k2]
B[3][:3]=sol([r[:3]for r in mp],[J(y),JT(y)+ww(y),(1-y)**4/4+rat*ww(y)])
@lru_cache(None)
def n(t):return 1+sum(n(v)for v in t)
@lru_cache(None)
def tr(k):
 if k==1:return ((),)
 ts=[t for i in range(1,k)for t in tr(i)]
 def gen(i,r):
  if r==0:yield ();return
  for j in range(i,len(ts)):
   t=ts[j];c=n(t)
   if c>r:break
   for it in gen(j,r-c):yield(t,)+it
 return tuple(gen(0,k-1))
def ma(T,B):
 N=len(T)+3;A=[[z]*N for t in range(N)]
 A[1][0]=2*o/3;A[2][:2]=[o/4,3*o/4]
 for i,t in enumerate(T):
  A[i+3][:3]=[w-dot(B[i],[D(r)[j]for r in T])for j,w in enumerate(I(t))]
  A[i+3][3:]=B[i]
 assert all(sum(r,z)==o-t for r,t in zip(A[3:],T))
 return A
def root(A):
 @lru_cache(None)
 def p(t):
  x=[o]*len(A)
  for c in t:
   v=p(c);x=[a*n(c)*dot(r[:i],v[:i])for i,(a,r)in enumerate(zip(x,A))]
  return x
 return p
A=ma(T,B);p=root(A)
Sg=lambda t:[p(t)[3+i]-dot(D(v),p(t)[:3])for i,v in enumerate(T)]
ALL=[t for k in range(1,6)for t in tr(k)]
M=[Sg(t)for t in ALL];j=dm(M).transpose().rref()[1];assert len(j)==4
Mi=dm([M[i]for i in j]).inv().to_list()
Pol=E.poly_ring(TT);h=Pol.gens[0];co=Pol.ring.ground_new
pz,po=Pol.zero,Pol.one;X=po-h
Rr=h*h+C(q)*h+co(R0);Jj=(2*h-1)*(66*h**4-132*h**3+84*h*h-18*h+1)/132
DI=[X**3/2-5*X*X/4+X,9*X*X/4-3*X**3/2,X**3-X*X]
Y=[];Fts=[]
for t in ALL:
 k=n(t);pp=p(t)
 er=[dot(A[i+3],pp)-(1-T[i])**k/k for i in [1,2,3]]
 if k<=3:
  assert not any(er);fco=[z]
 else:
  fco=sol([[v**q if q else o for q in range(k-2)]for v in T[1:k-1]], [u/W(v)for u,v in zip(er[:k-2],T[1:k-1])])
  assert all(dot(fco,[v**q if q else o for q in range(k-2)])==u/W(v)for u,v in zip(er,T[1:]))
 Fts.append(fco)
 Y.append(Rr*(X**k*co(o/k)-sum((co(q)*w for q,w in zip(pp[:3],DI)),pz))+Jj*sum((co(q)*h**i for i,q in enumerate(fco)),pz))
ZZ=[sum((co(q)*u for q,u in zip(r,[Y[i]for i in j])),pz)for r in Mi]
er=[w-sum((co(q)*u for q,u in zip(r,ZZ)),pz)for w,r in zip(Y,M)]
H3=prod(h-co(t)for t in T[1:])
qs=[e.exquo(H3)for e in er if e]
print('Literal four-donor rank and residual degrees',j,[(n(t),tr(n(t)).index(t),e.degree()-3)for t,e in zip(ALL,er)if e],flush=True)
print('Generic gcd',Pol.to_sympy(qs[0].gcd(qs[-1])),flush=True)
pp=[S.Poly(Pol.to_sympy(q).as_numer_denom()[0],TT,rv,domain=S.QQ)for q in qs]
rs=[]
for j in range(1,len(pp)):
 rr=S.Poly(S.resultant(pp[0].as_expr(),pp[j].as_expr(),TT),rv,domain=S.QQ)
 if rr:rs.append(rr)
g0=rs[0]
for r0 in rs[1:]:g0=g0.gcd(r0)
print('Resultant gcd rank compatibility factors',[(f.degree(),m,f.count_roots(-S.oo,S.oo))for f,m in g0.factor_list()[1]],flush=True)

# The nontrivial degree-seven branch.
f=next(f for f,m in g0.factor_list()[1]if f.degree()==7)
assert f.is_irreducible and f.count_roots(-S.oo,S.oo)==7
Ff=S.QQ.algebraic_field((f.monic(),rv));fzero,fone=Ff.zero,Ff.one
def cv(w):
 w=S.Poly(w,rv,domain=S.QQ);y=fzero
 for c0 in w.all_coeffs():y=y*Ff.unit+Ff.convert(c0)
 return y
def pol(p):
 p=S.Poly(p,TT);return S.Poly.from_dict({i:cv(c0)for i,c0 in p.terms()},TT,domain=Ff)
p0=pol(pp[0].as_expr())
for u in pp[1:]:p0=p0.gcd(pol(u.as_expr()))
assert p0.degree()==1
hh=-p0.monic().rep.nth(0);rr0=Ff.unit
def ev(u):
 np,dp=E.to_sympy(u).as_numer_denom()
 return cv(np)/cv(dp)
def peval(t,hh):
 w=fzero
 for q0 in t.to_dense():w=w*hh+ev(q0)
 return w
Df=lambda t:[(3*(1-t)**2-5*(1-t)+2)/2,9*(1-t)*t/2,3*(1-t)**2-2*(1-t)]
If=lambda t:[(1-t)**3/2-5*(1-t)**2/4+1-t,9*(1-t)**2/4-3*(1-t)**3/2,(1-t)**3-(1-t)**2]
Rf=lambda t:t*t-t+rr0
Jf=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
Wf=lambda t:Jf(t)/Rf(t)
raw=[ev(t)for t in T]+[hh];sig=[fone,fone/3,fzero]+raw
assert len(set(raw+[fzero,fone]))==7
assert all(Rf(t) and Jf(t)for t in raw[1:])
assert all(not peval(e,hh)for e in er)
Bh=[peval(u,hh)/Rf(hh)for u in ZZ]+[fzero]
Bf=[[ev(v)for v in u]+[fzero]for u in B]+[Bh]
def d0(a,b):return sum((u*v for u,v in zip(a,b)),fzero)
def mf(M):return DomainMatrix(M,(len(M),len(M[0])),Ff)
def maF(T,B):
 N=len(T)+3;A=[[fzero]*N for t in range(N)]
 A[1][0]=2*fone/3;A[2][:2]=[fone/4,3*fone/4]
 for i,t in enumerate(T):
  A[i+3][:3]=[w-d0(B[i],[Df(r)[j]for r in T])for j,w in enumerate(If(t))]
  A[i+3][3:]=B[i]
 assert all(sum(r,fzero)==fone-t for r,t in zip(A[3:],T))
 return A
def rootF(A):
 @lru_cache(None)
 def p(t):
  x=[fone]*len(A)
  for c in t:
   v=p(c);x=[a*n(c)*d0(r[:i],v[:i])for i,(a,r)in enumerate(zip(x,A))]
  return x
 return p
def coeffF(cs,ys):
 return [p[0]for p in mf([[v**j if j else fone for j in range(len(cs))]for v in cs]).inv().matmul(mf([[u]for u in ys])).to_list()]
def polval(P,T):
 return sum((a*T**i if i else a for i,a in enumerate(P)),fzero)
AF=maF(raw,Bf);pf=rootF(AF);phys=[4,5,6,7]
EF=[list(map(ev,p))for p in Fts]
for t,F0 in zip(ALL,EF):
 assert all(d0(AF[i],pf(t))-(fone-sig[i])**n(t)/n(t)==Wf(sig[i])*polval(F0,sig[i])for i in phys)
print('Actual guarded truthful helper through all 17 original primitive profiles; all seven real embeddings.',flush=True)
# All next lower targets on the first five literal raw donors.
cof=Ff.poly_ring(TT);pT=cof.gens[0];co=cof.ring.ground_new
pz,po=cof.zero,cof.one;X=po-pT
Rr=pT*pT-pT+co(rr0)
Jj=(2*pT-1)*(66*pT**4-132*pT**3+84*pT*pT-18*pT+1)/132
assert Rr.gcd(Jj)==po
DI=[X**3/2-5*X*X/4+X,9*X*X/4-3*X**3/2,X**3-X*X]
def Ypoly(t,p,F0):
 return Rr*(X**n(t)*co(fone/n(t))-sum((co(q)*w for q,w in zip(p(t)[:3],DI)),pz))+Jj*sum((co(q)*pT**j for j,q in enumerate(F0)),pz)
def sour(t,p,T):
 pp=p(t);return [v-d0(Df(u),pp[:3])for u,v in zip(T,pp[3:])]
SS=[sour(t,pf,raw)for t in ALL];Y=[Ypoly(t,pf,F0)for t,F0 in zip(ALL,EF)]
ids=mf(SS).transpose().rref()[1];assert len(ids)==5
Mi=mf([SS[j]for j in ids]).inv().to_list()
Bs=[sum((co(q)*Y[j]for q,j in zip(r,ids)),pz)for r in Mi]
er=[y-sum((co(q)*v for q,v in zip(row,Bs)),pz)for y,row in zip(Y,SS)]
print('Actual rank5 next honest lower compatibility residuals',[(n(t),tr(n(t)).index(t),e.degree())for t,e in zip(ALL,er)if e],flush=True)
if any(er):
 gg=next(e for e in er if e)
 for u in er:
  if u:gg=gg.gcd(u)
 print('All fourth honest residual gcd degree',gg.degree(),flush=True)

 H4=prod(pT-co(t)for t in raw[1:])
 qq=gg.exquo(H4)
 print('After removing four prior actual honest-like clocks, gcd degree',qq.degree(),'real rank guards',flush=True)
 assert qq.gcd(Rr)==po and qq.gcd(Jj)==po
 print('Remaining cubic is coprime to both R and J5.',flush=True)
 print('Remaining fourth-row factor is irreducible cubic over the degree-seven field.',flush=True)

 assert qq.degree()==3 and len(qq.factor_list()[1])==1
 assert qq.gcd(Bs[4])==po
 P=S.Poly(cof.to_sympy(qq),TT,rv,domain=S.QQ)
 N=S.Poly(S.resultant(f.as_expr(),P.as_expr(),rv),TT,domain=S.QQ)
 assert [(p.degree(),e,p.count_roots(-S.oo,S.oo))for p,e in N.factor_list()[1]]==[(21,1,19)]
 print('Fourth-clock norm irreducible degree 21 with nineteen distinct real roots.',flush=True)

# Build in the genuine cubic extension of the degree-seven field.
class Z:
 def __init__(self,p):
  if isinstance(p,Z):self.p=p.p
  elif hasattr(p,'ring') and p.ring==pT.ring:self.p=p % qq
  else:self.p=co(Ff.convert(p)) % qq
 def __bool__(self):return bool(self.p)
 def __eq__(self,u):return self.p==Z(u).p
 def __neg__(self):return Z(-self.p)
 def __add__(self,u):return Z(self.p+Z(u).p)
 __radd__=__add__
 def __sub__(self,u):return self+-Z(u)
 def __rsub__(self,u):return Z(u)+-self
 def __mul__(self,u):return Z(self.p*Z(u).p)
 __rmul__=__mul__
 def inv(self):
  assert self
  s,t,g=self.p.gcdex(qq);assert g==po
  return Z(s)
 def __truediv__(self,u):return self*Z(u).inv()
 def __rtruediv__(self,u):return Z(u)*self.inv()
 def __pow__(self,n):
  assert n>=0;u=Z(1);v=self
  for _ in range(n):u=u*v
  return u
zz,oo=Z(0),Z(1);zc=Z(pT);r0z=Z(rr0);hz=Z(hh)
rawz=[Z(u)for u in raw]+[zc]
def Rz(t):return t*t-t+r0z
def Jz(t):return (2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
def Wz(t):return Jz(t)/Rz(t)
assert all(rawz[i]!=rawz[j]for i in range(len(rawz))for j in range(i))
assert all(u and u!=oo for u in rawz)
assert all(Rz(u) and Jz(u)for u in rawz[1:])
Bz=[Z(u)/Rz(zc)for u in Bs]+[zz]
assert Bz[4]
Bnew=[[Z(v)for v in u]+[zz]for u in Bf]+[Bz]
def Dt(t):return [(3*(1-t)**2-5*(1-t)+2)/2,9*(1-t)*t/2,3*(1-t)**2-2*(1-t)]
def It(t):return [(1-t)**3/2-5*(1-t)**2/4+1-t,9*(1-t)**2/4-3*(1-t)**3/2,(1-t)**3-(1-t)**2]
def dot2(a,b):return sum((u*v for u,v in zip(a,b)),zz)
A4=[[zz]*9 for _ in range(9)]
A4[1][0]=oo*2/3;A4[2][:2]=[oo/4,3*oo/4]
for i,t in enumerate(rawz):
 A4[i+3][:3]=[w-dot2(Bnew[i],[Dt(r)[j]for r in rawz])for j,w in enumerate(It(t))]
 A4[i+3][3:]=Bnew[i]
sig=[oo,oo/3,zz]+rawz
assert all(sum(u,zz)==oo-t for u,t in zip(A4,sig))
@lru_cache(None)
def pz0(t):
 u=[oo]*9
 for c in t:
  v=pz0(c);u=[a*n(c)*dot2(row[:i],v[:i])for i,(a,row)in enumerate(zip(u,A4))]
 return u
ALL6=[t for k in range(1,7)for t in tr(k)]
@lru_cache(None)
def gam(t):return n(t)*prod(gam(u)for u in t)
@lru_cache(None)
def phiz(t):
 v=[oo]*9
 for u in t:
  w=phiz(u);v=[a*dot2(r[:i],w[:i])for i,(a,r)in enumerate(zip(v,A4))]
 return v
def es(t,i):return dot2(A4[i],pz0(t))-(oo-sig[i])**n(t)/n(t)
def src2(t):return [u-dot2(Dt(x),pz0(t)[:3])for u,x in zip(pz0(t)[3:],rawz)]
def rowbasis(M):
 C=[list(r)for r in M];rows=list(range(len(C)));jj=[]
 for j in range(len(C[0])):
  k=len(jj);i=next((u for u in range(k,len(C))if C[u][j]),None)
  if i is None:continue
  C[i],C[k]=C[k],C[i];rows[i],rows[k]=rows[k],rows[i]
  w=C[k][j].inv()
  C[k]=[a*w for a in C[k]]
  for i in range(k+1,len(C)):
   if C[i][j]:
    a=C[i][j]
    C[i]=[u-a*v for u,v in zip(C[i],C[k])]
  jj.append(j)
 return rows[:len(jj)],jj
for t,F0 in zip(ALL,EF):
 cc=list(map(Z,F0))
 assert all(es(t,i)==Wz(sig[i])*sum((c*sig[i]**j for j,c in enumerate(cc)),zz)for i in [4,5,6,7,8])
print('All original lower traces on the real cubic fourth-row branch verified.',flush=True)
assert all(pz0(t)==[u*gam(t)/n(t)for u in phiz(t)]for t in ALL6)
print('Both actual recursions agree on all 37 profiles through size six.',flush=True)
MS=[src2(t)for t in ALL6]
for k in (5,6):
 rows,cols=rowbasis(MS[:len([t for t in ALL6 if n(t)<=k])])
 print('Actual full raw donor rank through',k,len(rows),rows,cols,flush=True)

# Seek a good simple reduction of the degree-(7,3) field.
from itertools import combinations
def rmod(x,p):
 a,b=int(x.numerator),int(x.denominator)
 return a*pow(b,-1,p)%p
def amod(x,rr,p):
 out=0
 for u in x.to_list():out=(rr*out+rmod(u,p))%p
 return out
def pmod(P,rr,zz,p):
 out=0
 for u in P.to_dense():out=(zz*out+amod(u,rr,p))%p
 return out
def rf(q,p):return int(q.numerator)*pow(int(q.denominator),-1,p)%p
def solm(A,B,p):
 n=len(A);C=[list(a)+list(b)for a,b in zip(A,B)]
 for i in range(n):
  j=next(j for j in range(i,n)if C[j][i]%p);C[i],C[j]=C[j],C[i]
  a=pow(C[i][i],-1,p);C[i]=[x*a%p for x in C[i]]
  for j in range(n):
   if j==i:continue
   a=C[j][i];C[j]=[(x-a*y)%p for x,y in zip(C[j],C[i])]
 return [r[n:]for r in C]
def rankm(A,p):
 C=[list(r)for r in A];ii=list(range(len(C)));jj=[]
 for j in range(len(C[0])):
  k=len(jj);ls=[i for i in range(k,len(C))if C[i][j]%p]
  if not ls:continue
  i=ls[0];C[i],C[k]=C[k],C[i];ii[i],ii[k]=ii[k],ii[i]
  a=pow(C[k][j]%p,-1,p);C[k]=[v*a%p for v in C[k]]
  for i in range(k+1,len(C)):
   a=C[i][j];C[i]=[(x-a*y)%p for x,y in zip(C[i],C[k])]
  jj.append(j)
 return ii[:len(jj)],jj
def evalpoly(v,t,p):
 out=0
 for x in reversed(v):out=(out*t+x)%p
 return out
def trial(pr,rr,zz):
 def cv(x):return amod(x,rr,pr)
 def d0(a,b):return sum(x*y for x,y in zip(a,b))%pr
 def Df(t):return [rf(F(1,2),pr)*(3*(1-t)**2-5*(1-t)+2)%pr,rf(F(9,2),pr)*(1-t)*t%pr,(3*(1-t)**2-2*(1-t))%pr]
 def If(t):return [(rf(F(1,2),pr)*(1-t)**3-rf(F(5,4),pr)*(1-t)**2+1-t)%pr,
   (rf(F(9,4),pr)*(1-t)**2-rf(F(3,2),pr)*(1-t)**3)%pr,((1-t)**3-(1-t)**2)%pr]
 def R0(t):return (t*t-t+rr)%pr
 def J0(t):return (2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)*pow(132,-1,pr)%pr
 def w0(t):return J0(t)*pow(R0(t),-1,pr)%pr
 Raw=[cv(x)for x in raw]+[zz]
 if len(set([0,1]+Raw))!=8:return
 if any(not (R0(x) and J0(x))for x in Raw[1:]):return
 Br=[[cv(x)for x in r]+[0]for r in Bf]+[[pmod(x,rr,zz,pr)*pow(R0(zz),-1,pr)%pr for x in Bs]+[0]]
 if not Br[-1][4]:return
 N=9;A=[[0]*N for _ in range(N)]
 A[1][0]=rf(F(2,3),pr);A[2][:2]=[rf(F(1,4),pr),rf(F(3,4),pr)]
 for i,t in enumerate(Raw):
  A[i+3][:3]=[(u-d0(Br[i],[Df(r)[j]for r in Raw]))%pr for j,u in enumerate(If(t))]
  A[i+3][3:]=Br[i]
 x0=[1,pow(3,-1,pr),0]+Raw
 assert all(sum(row)%pr==(1-x)%pr for row,x in zip(A,x0))
 @lru_cache(None)
 def p0(t):
  v=[1]*N
  for u in t:
   w=p0(u);v=[a*n(u)*d0(row[:i],w[:i])%pr for i,(a,row)in enumerate(zip(v,A))]
  return v
 def sr(t):return [(u-d0(Df(x),p0(t)[:3]))%pr for u,x in zip(p0(t)[3:],Raw)]
 def e(t,i):return (d0(A[i],p0(t))-(1-x0[i])**n(t)*pow(n(t),-1,pr))%pr
 ids=[4,5,6,8];tts=[x0[i]for i in ids]
 ts0=[t for k in range(1,7)for t in tr(k)]
 M0=[sr(t)for t in ts0];rrs,cc=rankm(M0[:17],pr)
 if len(rrs)!=6:return
 def interp(xx,yy):
  return [q[0]for q in solm([[pow(a,j,pr)for j in range(len(xx))]for a in xx],[[y]for y in yy],pr)]
 pol=lambda a:S.Poly(a,TT,modulus=pr)
 R1=pol(TT**2-TT+rr);P1=pol((2*TT-1)*(66*TT**4-132*TT**3+84*TT*TT-18*TT+1)*pow(132,-1,pr))
 X=pol(1-TT)
 D1=[X**3*rf(F(1,2),pr)-X**2*rf(F(5,4),pr)+X,
     X**2*rf(F(9,4),pr)-X**3*rf(F(3,2),pr),X**3-X**2]
 yy=[];V=[]
 for t in ts0:
  k=n(t);phi=p0(t)
  if k<=3:
   if any(e(t,i)for i in ids+[7]):return
   f0=[0]
  else:
   nn=k-2
   f0=interp(tts[:nn],[e(t,i)*pow(w0(x0[i]),-1,pr)%pr for i in ids[:nn]])
   if k<=5:
    if any(e(t,i)!=w0(x0[i])*evalpoly(f0,x0[i],pr)%pr for i in ids+[7]):return
  yy.append(R1*(X**k*pow(k,-1,pr)-sum((d*u for d,u in zip(D1,phi[:3])),pol(0)))+P1*pol(sum(q*TT**j for j,q in enumerate(f0))))
  dev=[(u-pow(1-tt,k-1,pr))%pr for u,tt in zip(phi,x0)]
  f1=interp(tts[:3],[dev[i]*pow(w0(x0[i]),-1,pr)%pr for i in ids[:3]])
  assert all(dev[i]==w0(x0[i])*evalpoly(f1,x0[i],pr)%pr for i in ids+[7])
  V.append([int(j==k-1)for j in range(6)]+[dev[i]for i in [1,2,3,7]]+f1)
 B1=solm([M0[i]for i in rrs],[[int(yy[j].nth(k))%pr for k in range(9)]for j in rrs],pr)
 pp0=[pol(sum(q*TT**k for k,q in enumerate(u)))for u in B1]
 ee=[y-sum((u*q for u,q in zip(row,pp0)),pol(0))for y,row in zip(yy,M0)]
 H4=pol(prod(TT-t for t in tts));Q=[]
 for k,e0 in enumerate(ee[17:]):
  if not e0:continue
  q0,r0=e0.div(H4)
  assert r0.is_zero
  Q.append((k,q0))
 for (i,q),(j,w)in combinations(Q,2):
  if q.degree()==w.degree()==4 and q.gcd(w).degree()==0:
   print("Good reduction",pr,rr,zz,"literal low pivot",rrs,"formal model rank",len(rankm(V,pr)[0]),flush=True)
   print("Original fifth residual quartics",i,j,list(map(int,q.all_coeffs())),list(map(int,w.all_coeffs())),flush=True)
   return True
 return False

# Fixed good reduction, with every rational coefficient and Vandermonde
# denominator actually checked by the calls above.
pr,rr,zz=101,19,7
fr=[rmod(u,pr)for u in f.monic().all_coeffs()][::-1]
assert evalpoly(fr,rr,pr)==0
assert evalpoly([i*fr[i]%pr for i in range(1,len(fr))],rr,pr)
assert pmod(qq,rr,zz,pr)==0
assert pmod(qq.diff(pT),rr,zz,pr)
assert trial(pr,rr,zz)
