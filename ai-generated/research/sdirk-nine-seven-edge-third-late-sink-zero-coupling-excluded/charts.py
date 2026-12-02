from pathlib import Path
import sys
pre=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'
sys.path.insert(0,str(pre))
from sinks import data,curve,det,segre4
from flint import nmod_poly as NP
def calc(q,u,x,y,cn,iv):
 z,e=cn(0),cn(1);I=7*q;c=3*q;g=curve.head(q,u,x,y,cn,iv);H=g['old'];Uc=curve.ev(curve.fac(H[:4]),c);w=g['sc'];L=g['L'];M=g['m'];S=[I*(g['Y']-I*g['D']),-g['Y'],g['D']];B=g['B'](S[0]);psi=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v));guard=[e,e,curve.ev(L(3),x),curve.ev(L(3),y),Uc-w*curve.ev(L(3),c)]
 def at(E):
  ast=M(3,curve.mul(E,L(3)));ds=psi(L(3));out=[]
  for j,h in enumerate(H):
   if j==4:A,dr=ast,ds
   else:
    V=curve.fac(H[:j]+H[j+1:4]);vc=curve.ev(V,c);A=Uc*M(3,curve.mul(E,V))-w*ast*vc;dr=Uc*psi(V)-w*ds*vc
   out.append(curve.ev(B,h)*A+curve.ev(E,h)*dr)
  return out
 R=list(zip(*(at(E)for E in ([e],[z,e],[z,z,e]))));return R,guard
def dual(s,p,cn,iv):
 z,e=cn(0),cn(1)
 class Q:
  def __init__(self,a=0,b=None):
   if isinstance(a,Q):self.a,self.b=a.a,a.b
   else:self.a,self.b=(cn(a)if isinstance(a,int)else a),(z if b is None else b)
  def __add__(self,x):x=Q(x);return Q(self.a+x.a,self.b+x.b)
  __radd__=__add__
  def __neg__(self):return Q(-self.a,-self.b)
  def __sub__(self,x):return self+-Q(x)
  def __rsub__(self,x):return Q(x)+(-self)
  def __mul__(self,x):
   x=Q(x);return Q(self.a*x.a-p*self.b*x.b,self.a*x.b+self.b*x.a+s*self.b*x.b)
  __rmul__=__mul__
  def __pow__(self,n):
   b=Q(1);a=self
   while n:
    if n%2:b=b*a
    if n>1:a=a*a
    n//=2
   return b
  def __eq__(self,x):x=Q(x);return self.a==x.a and self.b==x.b
  def inv(self):assert self.b==z;return Q(iv(self.a))
 return Q,Q(z,e)
def cp(q,u,s,cn,iv):
 e=cn(1);z=cn(0);c=3*q
 g=curve.head(q,u,z,z,cn,iv);M=g['m'];G=curve.fac([u,2-u]);l=g['L'](3);la=M(7,[e]);c3=curve.ev(l,c)
 def d(p):
  U=curve.mul(G,[p,-s,e]);return la*curve.ev(U,c)-c3*M(4,U)
 a=d(z);b=d(e)-a;assert b!=z;return -a*iv(b),b
def sheets(q,u,x,y,cn,iv):
 o,e=cn(0),cn(1);I=7*q;c=3*q;g=curve.head(q,u,x,y,cn,iv);H=g['old'];Uc=curve.ev(curve.fac(H[:4]),c);w=g['sc'];L=g['L'];M=g['m'];guard=[e,e,curve.ev(L(3),x),curve.ev(L(3),y),Uc-w*curve.ev(L(3),c)]
 def at(r,t):
  E=curve.fac([I,r]);ast=M(3,curve.mul(E,L(3)));S=[t,-g['Y'],g['D']];B=g['B'](t);psi=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v));ds=psi(L(3));out=[]
  for j,h in enumerate(H):
   if j==4:A,dr=ast,ds
   else:
    V=curve.fac(H[:j]+H[j+1:4]);vc=curve.ev(V,c);A=Uc*M(3,curve.mul(E,V))-w*ast*vc;dr=Uc*psi(V)-w*ds*vc
   out.append(curve.ev(B,h)*A+curve.ev(E,h)*dr)
  return out
 B=[at(r,t) for r,t in ((o,o),(e,o),(o,e),(e,e))]
 Z=[[a,b-a,c-a,d-b-c+a]for a,b,c,d in zip(*B)]
 return Z,guard
def solve(A,v,iv):
 n=len(A);Z=[list(r)+[a]for r,a in zip(A,v)];den=det(A);z=A[0][0]-A[0][0];assert den!=z
 for i in range(n):
  j=next(k for k in range(i,n)if Z[k][i]!=z);Z[i],Z[j]=Z[j],Z[i];k=iv(Z[i][i]);Z[i]=[x*k for x in Z[i]]
  for j in range(n):
   if j!=i:
    k=Z[j][i];Z[j]=[x-k*y for x,y in zip(Z[j],Z[i])]
 return [r[-1]for r in Z],den
def late(q,u,cn,iv):
 I=7*q;e=cn(1);z=cn(0);g=curve.head(q,u,z,z,cn,iv);M=g['m'];A=[M(2,[z]*i+[-I,e])for i in range(6)];v,den=solve([A[i:i+3]for i in range(3)],[-A[j]for j in (3,4,5)],iv)
 return v+[e],den
def quarticfamilies(q,u,x,y,cn,iv,mode):
 if mode=='four':return sheets(q,u,x,y,cn,iv)
 return calc(q,u,x,y,cn,iv)
def checks(Z,mode):
 return segre4(Z)if mode=='four'else [det([Z[i]for i in range(4)if i!=j])for j in range(4)]
def anchor(q,u,x,y,cn,iv,mode):
 Z,D=quarticfamilies(q,u,x,y,cn,iv,mode);assert D[2]==cn(0)
 rows=[[a*D[i] for a in Z[i]]for i in (0,1,3,4)]
 return checks(rows,mode)
def singleton(q,u,s,cn,iv,mode):
 pp,b=cp(q,u,s,cn,iv);Q,x=dual(s,pp,cn,iv);R,g=quarticfamilies(Q(q),Q(u),x,Q(s)-x,Q,Q.inv,mode);assert g[4]==Q(0)
 assert all(a.b==cn(0)for a in R[0]+R[1]);assert all(a.a+s*a.b==b.a and -a.b==b.b for a,b in zip(R[2],R[3]))
 Z=[[v.a for v in R[0]],[v.a for v in R[1]],[v.a for v in R[2]],[v.b for v in R[2]]]
 return checks(Z,mode),9*q*q-3*q*s+pp
def cubic(P,cn,iv,scalaronly):
 o,e=cn(0),cn(1)
 class Alg:
  def __init__(self,a=0):
   if isinstance(a,Alg):self.v=a.v
   elif isinstance(a,(tuple,list)):self.v=list(a)+[o]*(3-len(a))
   else:self.v=[cn(a)if isinstance(a,int)else a,o,o]
  def __add__(self,b):return Alg([v+w for v,w in zip(self.v,Alg(b).v)])
  __radd__=__add__
  def __neg__(self):return Alg([-v for v in self.v])
  def __sub__(self,b):return self+-Alg(b)
  def __rsub__(self,b):return Alg(b)+(-self)
  def __mul__(self,b):
   a=self.v;b=Alg(b).v;v=[o]*5
   for j in range(3):
    for k in range(3):v[j+k]+=a[j]*b[k]
   for j in (4,3):
    for k in range(3):v[j-3+k]-=v[j]*P[k]
   return Alg(v[:3])
  __rmul__=__mul__
  def __pow__(self,n):
   b=Alg(1);a=self
   while n:
    if n&1:b=b*a
    if n>1:a=a*a
    n//=2
   return b
  def __eq__(self,x):return self.v==Alg(x).v
  def inv(self):
   if self.v[1:]==[o,o]:return Alg(iv(self.v[0]))
   assert not scalaronly
   basis=[Alg([e]),Alg([o,e]),Alg([o,o,e])];mat=list(map(list,zip(*[(self*b).v for b in basis])));d=det(mat);assert d!=o
   out=[]
   for j in range(3):out.append(det([[([e,o,o][i]if h==j else x) for h,x in enumerate(r)]for i,r in enumerate(mat)])*iv(d))
   a=Alg(out);assert a*self==Alg(1);return a
 return Alg,Alg([o,e,o])
def lateprobe(q,u,Q,f,mode,cn,iv):
 z,e=cn(0),cn(1);I=7*q;c=3*q;pair=[Q[1]+f*(Q[2]+f),Q[2]+f,e];assert curve.mul([-f,e],pair)==Q
 E,Sm=(pair,curve.fac([I,f]))if mode=='five'else (curve.fac([I,f]),pair)
 ss=-Sm[1];get=lambda s:curve.head(q,u,s,z,cn,iv);g0,g1=get(z),get(e)
 a=g0['Y']-ss*g0['D'];b=g1['Y']-ss*g1['D']-a;s=-a*iv(b);g=get(s);assert g['Y']==ss*g['D'];S=[v*g['D']for v in Sm];B=g['B'](S[0]);L3=g['L'](3);M=g['m']
 W=curve.ev(B,c)*M(3,curve.mul(E,L3))+curve.ev(E,c)*(M(2,curve.mul(S,L3))-M(3,curve.mul(B,L3)))
 return b,s,W,g['D']
