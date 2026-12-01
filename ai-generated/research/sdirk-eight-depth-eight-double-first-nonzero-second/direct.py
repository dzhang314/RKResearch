"""Independent literal factorial heads, four evaluations/Bézoutian, and 142 full 3x12 specializations."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from math import prod,factorial
from functools import lru_cache
from flint import fmpz_poly as Z,fmpq_poly as Q
import hashlib
R=Path(__file__).resolve().parent;raw=SourceFileLoader('tree',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module();X=Z([0,1]);V=Z([0,1]);O=Z([1]);ZERO=Z([])
def donor(g):return [('CCC',1),('CC',-5*g),('C',6*g*g),('',-2*g**3)]
def tail(g,v,rev):
 s=2*(3*v-2);k=-2*(4*v-(1+2*v-v*v)*(2-v));return [('CN',-s),('IN',s*(1-g*(1+v))),('NN',k)] if rev else [('NC',s),('NI',-s*g*(1+v)),('NN',k)]
def rawread(g,w):return raw.hor(raw.raw(w.replace('N','A')),g)
def cut(g,pre,slots):
 @lru_cache(None)
 def w(s):return sum(u*rawread(g,p+s) for p,u in pre)
 def moment(marks):
  z=0
  for bits in product((0,1),repeat=len(marks)):
   word=['N']*slots;c=1
   for (s,x,d),b in zip(marks,bits):assert word[s]=='N';word[s]='I' if b else 'C';c*=(-x if b else d)
   z+=c*w(''.join(word))
  return z
 l=moment(())
 return lambda a,b:l*moment(a+b)-moment(a)*moment(b)
def normQ(g):
 F=cut(g,donor(g),4)
 def sample(x):
  a=(0,x,1)
  def trans(j):return (j,-F((a,),((j,0,1),)),F((a,),((j,1,0),)))
  c,d=trans(1),trans(2);b=(1,-F(((1,0,1),),(d,)),F(((1,1,0),),(d,)))
  return F((a,),(c,d)),F((a,b),(d,))
 def pc(a,b,c,z):
  even,r=divmod(b+c-2*a,2);assert r.is_zero();odd,r=divmod(b-c,2);assert r.is_zero();third,r=divmod(z-a-4*even-2*odd,6);assert r.is_zero();return [a,odd-third,even,third]
 f,h=(pc(*r) for r in zip(*(sample(i) for i in [0,1,-1,2])));T=[[ZERO]*3 for _ in range(3)]
 for i in range(4):
  for j in range(i):
   z=f[i]*h[j]-h[i]*f[j]
   for k in range(i-j):T[i-1-k][j+k]+=z
 a,b,c=T[0];d,e,f=T[1];i,j,k=T[2];return a*(e*k-f*j)-b*(d*k-f*i)+c*(d*j-e*i)
def normOther(g):
 v=V;S=sum(a*b*rawread(g,w+'NN'+r) for w,a in donor(g) for r,b in tail(g,v,True));F=cut(g,tail(g,v,False),5);c=(1,1-g,1);d=(2,1-g,1)
 def readings(ids):return [F(((0,x,z),),ids) for x,z in [(0,1),(1,0)]]
 u,z=readings((c,));a,b=readings((c,d));eq=a*z-b*u;assert (S.degree(),eq.degree())==(3,12);return S.resultant(eq)
def interpolate(z):
 # consecutive evaluations at g=2,...; degree bound is 12*7+3*19=141.
 w=Q([1]);out=Q([]);i=0;z=list(z)
 while z:
  out+=w*z[0];z=[b-a for a,b in zip(z,z[1:])];w=w*Q([-2-i,1])/(i+1);i+=1
 assert out.denom()==1;return out.numer()
def prim(v):return (v if v.leading_coefficient()>0 else -v)//v.content()
def sha(v):return hashlib.sha256((';'.join(map(str,v))+';').encode()).hexdigest()
if __name__=='__main__':
 a=prim(normQ(X));assert a.degree()==204 and sha(a)=='8dd22be74f346a0f9dc0c6c30dc059c8bdead46dcb650f10dab8e2a229fbe51b';print('literal cubic donor, four first-clock probes and 3x3 Bezoutian: full degree 204 matched')
 b=prim(interpolate(normOther(g) for g in range(2,144)));assert b.degree()==118 and sha(b)=='94bb5d87296d8623bf9f0571e045e0fe2eb41d60607ec698a168c3052a01c9d3';print('literal reflected operator, two independent covariances: 142 padded-degree-correct evaluations match the complete degree 118')
 assert prim(a.gcd(b))==X**28;print('independent original common factor g^28 only; no assumed nonzero physical norm, ratio slope, or individual internal b')
