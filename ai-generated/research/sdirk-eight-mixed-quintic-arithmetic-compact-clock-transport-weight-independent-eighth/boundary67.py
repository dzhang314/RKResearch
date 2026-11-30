"""Original finite and blown-up diagonal branches; coefficient field K=Q(v,u)."""
from pathlib import Path
import sys
from functools import lru_cache,reduce
from math import comb
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
fourth=here.parent/'sdirk-eight-mixed-quintic-arithmetic-fourth-boundary-weight-independent-eighth'
sys.path.insert(0,str(fourth))
from fourthbound import QP,Q,f,sha256
class Coeff:
 def __init__(self):
  x=QP([0,1]);a=x**3-4*x**2+x/2;b=-3*x**2+8*x+Q(1,2);self.H=a*a-b*b/2;assert len(self.H.factor()[1])==1;self.o=QP([1]);self.z=QP([]);self.V=(-a*self.inv(b))%self.H;self.U=x-self.V;mu=self.mul
  assert 2*mu(self.V,self.V)==1 and mu(self.U,mu(self.U,self.U))-4*mu(self.U,self.U)-self.U+2==0
  self.bs={(i,j):mu(x,y) for i,x in enumerate((self.o,self.V)) for j,y in enumerate((self.o,self.U,mu(self.U,self.U)))}
 def mul(self,a,b):return (a*b)%self.H
 def inv(self,z):
  d,a,b=z.xgcd(self.H);assert d.degree()==0;return a/d[0]
 def poly(self,terms,n,g=0):
  a=[self.z]*(n+1)
  for (i,j,k,t,s),c in terms.items():
   if k==g:a[s]=a[s]+c*self.bs[i,j]
  return cut(a)
def cut(a):
 while a and a[-1].is_zero():a.pop()
 return a
def kpadd(a,b,E):
 z=E.z
 return cut([(a[i] if i<len(a) else z)+(b[i] if i<len(b) else z) for i in range(max(len(a),len(b)))])
def kpsub(a,b,E):return kpadd(a,[-q for q in b],E)
def kpmul(a,b,E):
 if not a or not b:return []
 c=[E.z for _ in range(len(a)+len(b)-1)]
 for i,x in enumerate(a):
  if not x.is_zero():
   for j,y in enumerate(b):
    if not y.is_zero():c[i+j]+=E.mul(x,y)
 return cut(c)
def kpdiv(a,b,E):
 a=a[:];iv=E.inv(b[-1]);bm=[E.mul(z,iv) for z in b];n=len(a)-len(b)+1;q=[E.z]*max(0,n)
 for i in range(n-1,-1,-1):
  h=a[i+len(b)-1];q[i]=E.mul(iv,h)
  if not h.is_zero():
   for j,y in enumerate(bm):a[i+j]-=E.mul(y,h)
 return cut(q),cut(a[:len(b)-1])
def kpgcd(a,b,E):
 while b:
  r=kpdiv(a,b,E)[1];a,b=b,r
 if not a:return []
 w=E.inv(a[-1]);return [E.mul(z,w) for z in a]
def kpx(a,m,E):return kpdiv(a,m,E)[1]
def kinv(x,m,K):
 a,b=m,x;u,v=[],[K.o]
 while b:
  q,r=kpdiv(a,b,K);a,b=b,r;u,v=v,kpsub(u,kpmul(q,v,K),K)
 assert len(a)==1;iv=K.inv(a[0]);R=kpx([K.mul(w,iv) for w in u],m,K);assert kpx(kpmul(R,x,K),m,K)==[K.o];return R
def run(PP):
 E=Coeff();K=E;maxk=8
 for label,ps in [('finite',PP),('infinity',[f.C.from_dict({(i,j,g+n-s,0,s):a for (i,j,g,t,s),a in z.to_dict().items()}) for z,n in zip(PP,(31,64))])]:
  terms=[P.to_dict() for P in ps];A,B=[[K.poly(tr,p.degrees()[4],j) for j in range(maxk+1)] for tr,p in zip(terms,ps)]
  AA,BB=A[0],B[0]
  assert (len(AA)-1,len(BB)-1)==((31,64) if label=="finite" else (41,68))
  if label=='infinity':assert all(x.is_zero() for x in AA[:31]+BB[:64]);AA,BB=AA[31:],BB[64:];assert AA[0]!=0 and BB[0]!=0
  G=kpgcd(AA,BB,K);assert len(G)-1==(2 if label=='finite' else 4);V=kpdiv(BB,G,K);assert not V[1] and kpgcd(V[0],G,K)==[K.o] and kpgcd([j*w for j,w in enumerate(G) if j],G,K)==[K.o]
  print('exact common simple',label,'rank',len(G)-1,'coeff lengths',[max(len(str(x)) for x in G)],flush=True)
  # Every B-root in this common etale algebra lifts uniquely. Work in K[w]/G.
  mul=lambda a,b:kpx(kpmul(a,b,K),G,K);add=lambda a,b:kpadd(a,b,K);scale=lambda a,w:[x*w for x in a];red=lambda a:kpx(a,G,K)
  def push(z):
   arr={}
   for i,fg in enumerate(z):
    for j in range(maxk-i+1):arr[i,j]=red([comb(n,j)*x for n,x in enumerate(fg) if n>=j])
   return arr
  As,Bs=push(A),push(B);unit=kinv(Bs[0,1],G,K);D=[[] for _ in range(maxk+1)];H=[[[] for t in range(maxk+1)] for z in range(maxk+1)];H[0][0]=[K.o];acc=[]
  def series(p,j):return reduce(add,(mul(p[i,k],H[k][j-i]) for i in range(j+1) for k in range(j-i+1)),[])
  for j in range(maxk+1):
   if j:
    for k in range(2,j+1):H[k][j]=reduce(add,(mul(H[k-1][l],D[j-l]) for l in range(1,j)),[])
    Bn=series(Bs,j);D[j]=scale(mul(unit,Bn),-1);H[1][j]=D[j]
   assert not series(Bs,j);acc.append(series(As,j))
  # At the k-th coefficient shrink the etale zero set; the first nonzero coefficient at each root gives its order.
  Gcur=G;vals=[]
  for j,a in enumerate(acc):
   nxt=kpgcd(Gcur,a,K);nr=len(Gcur)-len(nxt);vals.extend([j]*nr);Gcur=nxt
  assert Gcur==[K.o];print('original lifted individual orders',label,vals,flush=True)
  assert vals==([6,7] if label=='finite' else [2,2,2,8])
 print('exact diagonal valuation: 10x4 + (6+7) + (2+2+2+8) = 67',flush=True)
