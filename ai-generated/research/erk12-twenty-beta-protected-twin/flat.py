"""Exact 19-stage scalar extension and independent literal replay of actual flats."""
from prefix import *

def tr(P):
 P=list(P)
 while len(P)>1 and not P[-1]:P.pop()
 return P
def padd(P,Q,H):return tr([(P[i] if i<len(P) else H.zero)+(Q[i] if i<len(Q) else H.zero) for i in range(max(len(P),len(Q)))])
def neg(P):return [-a for a in P]
def pmul(P,Q,H):
 R=[H.zero]*(len(P)+len(Q)-1)
 for i,a in enumerate(P):
  for j,b in enumerate(Q):
   if a and b:R[i+j]+=a*b
 return tr(R)
def sc(c,P):return tr([c*x for x in P])
def ppow(P,n,H):
 r=[H.one]
 for _ in range(n):r=pmul(r,P,H)
 return r
def divp(P,Q,H):
 P=tr(P);Q=tr(Q)
 assert any(Q)
 if len(P)<len(Q):return [H.zero],P
 O=[H.zero]*(len(P)+1-len(Q))
 for j in range(len(O)-1,-1,-1):
  c=P[j+len(Q)-1]/Q[-1];O[j]=c
  for i,a in enumerate(Q):P[i+j]-=c*a
 return tr(O),tr(P)
def derive(P,H):
 return tr([a*i for i,a in enumerate(P)if i]) if len(P)>1 else [H.zero]
def ipoly(P,H):return [H.zero]+[a/(i+1)for i,a in enumerate(P)]
def polyroots(Y,H):return prodpoly([[-x,H.one]for x in Y],H)
def prodpoly(L,H):
 R=[H.one]
 for P in L:R=pmul(R,P,H)
 return R
def inverse(P,Q,H):
 t=[H.one];u=[H.zero];r=tr(P);v=tr(Q)
 while any(v):
  b,c=divp(r,v,H);t,u=u,padd(t,neg(pmul(b,u,H)),H);r,v=v,c
 assert len(r)==1 and r[0]
 return divp(sc(H.one/r[0],t),Q,H)[1]
def ellK(P,H):
 return sum((a/(i+1)/(i+2)for i,a in enumerate(P)),H.zero)
def prep_ref(F,R,H):
 I=inverse(F,R,H)
 J=divp(pmul(I,I,H),R,H)[1]
 return lambda P:ellK(divp(pmul(P,J,H),R,H)[1],H)

class Pair:
 __slots__=('a','b','H')
 def __init__(self,a,b,H):self.a=a;self.b=b;self.H=H
 def __bool__(self):return bool(self.a) or bool(self.b)
 def __eq__(self,v):
  v=self.H.cast(v);return self.a==v.a and self.b==v.b
 def __neg__(self):return Pair(-self.a,-self.b,self.H)
 def __add__(self,v):
  v=self.H.cast(v);return Pair(self.a+v.a,self.b+v.b,self.H)
 __radd__=__add__
 def __sub__(self,v):return self+-self.H.cast(v)
 def __rsub__(self,v):return self.H.cast(v)+-self
 def __mul__(self,v):
  v=self.H.cast(v);a,b=self.a,self.b;c,d=v.a,v.b
  return Pair(a*c-b*d*self.H.B0,a*d+b*c-b*d*self.H.B1,self.H)
 __rmul__=__mul__
 def inv(self):
  a,b=self.a,self.b
  D=a*a-a*b*self.H.B1+b*b*self.H.B0
  assert D
  return Pair((a-b*self.H.B1)/D,-b/D,self.H)
 def __truediv__(self,v):return self*self.H.cast(v).inv()
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  r=self.H.one;v=self
  while n:
   if n&1:r=r*v
   v=v*v;n//=2
  return r
class Extension:
 def __init__(self,B):
  self.B0,self.B1=B[:2]
  self.zero=Pair(Z,Z,self);self.one=Pair(O,Z,self);self.gen=Pair(Z,O,self)
 def cast(self,a):
  if isinstance(a,Pair):assert a.H is self;return a
  if isinstance(a,int):a=K(a)
  return Pair(a,Z,self)

def toQ(a):return q(str(a))
def boxZ():
 lo,hi=q(719,1000),q(720,1000)
 P=s.Poly(C3,X);sg=s.sign(P.eval(lo));assert sg*s.sign(P.eval(hi))==-1
 # The three disjoint opposite-sign brackets select the middle real root.
 assert P.eval(q(101,1000))*P.eval(q(102,1000))<0
 assert P.eval(q(1363,1000))*P.eval(q(1364,1000))<0
 for _ in range(256):
  m=(lo+hi)/2;g=s.sign(P.eval(m))
  if g==sg:lo=m
  else:assert g==-sg;hi=m
 return lo,hi
def prodI(a,b):
 v=[x*y for x in a for y in b];return min(v),max(v)
def signI(a,zbox):
 lo=hi=q(0)
 for c in a.to_list():
  lo,hi=prodI((lo,hi),zbox);v=toQ(c);lo+=v;hi+=v
 return (1 if lo>0 else -1 if hi<0 else 0)
def shape(N,edges):
 r=s.Poly(N,X);assert r.degree()>=len(edges)
 return all(r.eval(a)*r.eval(b)<0 for a,b in edges)
def scalar():
 psi=prep_ref(FF,RR,K)
 # R has an exact zero at 0 and five strict positive simple roots.
 bounds=[(q(a,1000),q(b,1000))for a,b in [(84,86),(265,267),(499,501),(734,735),(915,916)]]
 assert shape(R,bounds)
 # On each nonzero Radau node, the paired nearby factor products are positive.
 zb=boxZ();on=[e,x,y,z];eps=K.from_sympy(q(1,1000));fixed=[Z]+on+[v+eps for v in on]+[K(-1),K(-2)]
 for v in on:
  if v==z: a,b=zb
  else:a=b=K.to_sympy(v)
  for u,l in bounds:assert b+q(1,1000)<u or a>l
 BASE=polyroots(fixed,K)
 a,b,c,d=[psi([Z]*j+BASE)for j in range(4)]
 det=a*c-b*b
 assert signI(det,zb)==1
 B=[(b*d-c*c)/det,(b*c-a*d)/det,O]
 assert all(not psi([Z]*j+pmul(BASE,B,K))for j in range(2))
 assert signI(B[1]**2-4*B[0],zb)==1
 # Externally approximated decimal centers are used only to nominate brackets.
 def bb(t):return pe(B,K.from_sympy(t),K)
 aa,nn=[v for v in s.nroots(sum(K.to_sympy(c).evalf(50)*X**j for j,c in enumerate(B)))]
 box=[(q(int(t*100000)-1,100000),q(int(t*100000)+2,100000))for t in (aa,nn)]
 for l,u in box:assert signI(bb(l),zb)*signI(bb(u),zb)==-1
 assert box[0][1]<box[1][0]
 H=Extension(B);active=[H.cast(v)for v in fixed]+[H.gen,-H.cast(B[1])-H.gen]
 assert len(active)==13
 N=pmul(BASE,B,K)
 Np=derive(N,K)
 fs=list(map(H.cast,FF));rs=list(map(H.cast,RR));ns=list(map(H.cast,N));np=list(map(H.cast,Np))
 p=[];theta=[]
 for c0 in active:
  f=pe(fs,c0,H);a=pe(np,c0,H)
  assert f and a
  D,zero=divp(ns,[-c0,H.one],H);assert not any(zero)
  # Exact cardinal of the signed functional psi.
  mass=sum((v*H.cast(psi([Z]*j+[O]))for j,v in enumerate(D)),H.zero)
  p.append(f*f*mass/a);theta.append(f/a)
 assert all(p) and all(theta)
 for v in p+theta:v.inv()  # Nonzero in each guarded real evaluation.
 for j in range(11):
  assert sum((v*t**j for v,t in zip(p,active,strict=True)),H.zero)==H.one/(j+1)/(j+2)
 for j in range(15):
  assert sum((v*t**j/pe(fs,t,H)**2 for v,t in zip(p,active,strict=True)),H.zero)==H.cast(psi([Z]*j+[O]))
 for j in range(12):
  assert not sum((v*t**j/pe(fs,t,H)for v,t in zip(theta,active,strict=True)),H.zero)
 print('Pure moments through 10; exact reference reproduction through 14; final real clock brackets:',box,flush=True)
 return H,active,p,theta

def literal():
 A,F,corr,c=build(verbose=True)
 assert len(basis([v+[O if j+1==size(t)else Z for j in range(5)]for t,v in F.items()],[Z]*len(TT),K))==10
 coeff=[solve(list(F.values()),[O/j if size(t)==j else Z for t in TT],K)for j in range(1,6)]
 act=[solve(list(F.values()),[corr[t][j]for t in TT],K)for j in range(2)]
 H,actives,p,th=scalar()
 V=[[H.cast(a)for a in r]for r in A]
 P=[[H.cast(a)for a in r]for r in coeff+act]
 for c0 in actives[5:]:
  ds=pe([H.cast(a)for a in RR],c0,H)/pe([H.cast(a)for a in FF],c0,H)
  wt=[c0**j for j in range(1,6)]+[ds,c0*ds]
  V.append([sum((u*v for u,v in zip(row,wt,strict=True)),H.zero)for row in trans(P)]+[H.zero]*(len(V)-11))
 ids=[0,6]+list(range(8,19))
 assert len(V)==19 and all(len(row)==i for i,row in enumerate(V))
 assert [sum(V[i],H.zero)for i in ids]==actives
 return V,H,actives,p,th,ids

def check():
 V,H,S0,p,th,ids=literal()
 wall=tree(V,TT,H)
 E={t:[size(t)*ae(V[i],wall,t,H)for i in ids]for t in TT}
 for t,v in E.items():
  if size(t)<=4:assert all(a==x**size(t)for a,x in zip(v,S0,strict=True))
 allT=catalog(11)
 cache=set();cp=ct=0
 for t in allT:
  if any(size(k)>5 for k in t):continue
  n=size(t)
  h=sum(size(u)for u in t if size(u)<=4)
  ls=tuple(u for u in t if size(u)==5)
  cp+=1;ct+=n<=10
  if (h,ls) in cache:continue
  cache.add((h,ls))
  v=[x**h*prod((E[u][j]for u in ls),start=H.one)for j,x in enumerate(S0)]
  assert sum((r*u for r,u in zip(p,v,strict=True)),H.zero)==H.one/n/(n+1)
  if n<=10:assert not sum((r*u for r,u in zip(th,v,strict=True)),H.zero)
 print('Literal leaf-graft replay:',cp,'first-Beta flats through 11;',ct,'true literal flat nulls through 10;',len(cache),'unique paid profiles. Only flats claimed.')
 F9=tree(V,catalog(9),H)
 cls=[sum(row,H.zero)for row in V]
 rough=[i for i in range(19)if i not in ids]
 assert rough==[1,2,3,4,5,7]
 (t1,t2)=next((a,b)for a in TT if size(a)==5 for b in TT if size(b)==5
               if (E[a][2]-S0[2]**5)*(E[b][1]-S0[1]**5) != (E[b][2]-S0[2]**5)*(E[a][1]-S0[1]**5))
 T4b=[t for t in TT if size(t)==4]
 tw=next((a,a)for a in T4b if F9[(a,a)][6] != (F9[(a,a)][4]+F9[(a,a)][5])/2)
 U=[F9[t]for t in TT]+[F9[(t1,)],F9[(t2,)]]
 ranks=[]
 for n in range(6,11):
  more=U+[[c**j for c in cls]for j in range(5,n)]+([F9[tw]] if n>=9 else [])
  ranks.append(len(basis(more,[H.zero]*len(more),H)))
 assert ranks==[13,14,15,17,18]
 print('Exact independent physical flat flag ranks through 6,…,10:',ranks)
 # The following is a literal diagnostic, not part of the architecture theorem.
 for t,v in F9.items():
  if not (6<size(t)<=7) or all(size(u)<=5 for u in t):continue
  d=sum((w*v[i]for w,i in zip(p,ids,strict=True)),H.zero)-H.one/size(t)/(size(t)+1)
  if d:
   d.inv()
   print('This flat fixture already fails a true size-seven test:',t)
   break
 else:raise AssertionError('expected exact nonflat failure')
if __name__=='__main__':check()
