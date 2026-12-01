"""Independent original integral slice polys: literal rooted factorials, binary Bezoutian, then nested modular norm by <=3-dimensional multiplication."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from functools import lru_cache
from flint import fmpz_poly as Z, nmod_poly as M
import json
R=Path(__file__).resolve().parent;B=SourceFileLoader('raw7',str(R.parent/'sdirk-eight-depth-eight-two-ended-accelerated-quadratics/direct.py')).load_module()
old=B.old;X=Z([0,1]);zero=Z([]);one=Z([1]);p=1009
def exact(k,g,u):
 S=[i for i in range(3,8) if k!=i];s=2*(3*u-2);K=-2*(4*u-(1+2*u-u**2)*(2-u))
 @lru_cache(None)
 def scalar(w):
  ans=0
  for pre,c in [('NC',s),('NI',-s*g*(1+u)),('NN',K)]:
   ans+=c*old.hor(old.raw((pre+w).replace('N','A')),g)
  return ans
 def moment(mks):
  a=0
  for b in product([0,1],repeat=len(mks)):
   w=list('NNNNN');c=1
   for (i,x,z),t in zip(mks,b):w[i]='I' if t else 'C';c*=(-x if t else z)
   a+=c*scalar(''.join(w))
  return a
 l=moment(())
 def f(a,b):return l*moment(a+b)-moment(a)*moment(b)
 def read(x):
  a=(S[0]-3,x,1)
  def right(i):
   j=S[i]-4;return j,-f((a,),((j,0,1),)),f((a,),((j,1,0),))
  c,d=right(2),right(3);j=S[1]-3;b=(j,-f(((j,0,1),),(d,)),f(((j,1,0),),(d,)));return f((a,),(c,d)),f((a,b),(d,))
 def cube(vals):
  a,b,c,d=map(Z,vals);s,r=divmod(b+c-2*a,2);assert r.is_zero();t,r=divmod(b-c,2);assert r.is_zero();u,r=divmod(d-a-4*s-2*t,6);assert r.is_zero();return [a,t-u,s,u]
 polys=[cube(v) for v in zip(*(read(i) for i in [0,1,-1,2]))];f,h=polys;T=[[zero]*3 for _ in range(3)]
 for i in range(4):
  for j in range(i):
   q=f[i]*h[j]-h[i]*f[j]
   for n in range(i-j):T[i-1-n][j+n]+=q
 a,b,c=T[0];d,e,f=T[1];i,j,k=T[2];return a*(e*k-f*j)-b*(d*k-f*i)+c*(d*j-e*i)
def cube_mod(ys):
 a,b,c,d=(v%p for v in ys);s=(b+c-2*a)*pow(2,-1,p)%p;t=(b-c)*pow(2,-1,p)%p;u=(d-a-4*s-2*t)*pow(6,-1,p)%p;return M([a,t-u,s,u],p)
def norm(T,r):
 # Res_{126,3}(T,r) via multiplication by T on Fp[v]/(monic r). Full degree of T is 126.
 if not r:return 0
 d=r.degree();lc=int(r[d]);scale=pow(int(T[126]),3-d,p)*pow(lc,126,p)%p
 if not d:return scale
 mon=r*pow(lc,-1,p);v=M([0,1],p);col=T%mon;A=[]
 for j in range(d):A.append([int(col[i]) for i in range(d)]);col=(v*col)%mon
 if d==1:D=A[0][0]
 elif d==2:D=A[0][0]*A[1][1]-A[0][1]*A[1][0]
 else:
  a,b,c=A[0];d,e,f=A[1];i,j,k=A[2];D=a*(e*k-f*j)-b*(d*k-f*i)+c*(d*j-e*i)
 return scale*D%p
if __name__=='__main__':
 for k in range(3,8):
  G=zero
  for ratio in (1,2,0,-1,3):G=G.gcd(exact(k,X,ratio))
  assert G.degree()==36 and G//G.content()==X**36
  print('literal five-slice integral common content, double',k,': g^36')
 raw=json.loads((R/'residue.json').read_text());zs={k:M([int(t)%p for t in exact(k,3,X)],p) for k in (3,5)}
 for k in (3,5):
  r=raw[str(k)];F=zs[k];V=zs[8-k];C=M(r['centralNorm'],p);assert F==M(r['front'],p) and F.degree()==V.degree()==126
  for n in range(379):
   a=cube_mod([B.hist(3,n,i,'NNN') for i in (0,1,-1,2)]);assert int(C(n))==norm(V,a)
  assert F*M(r['bezoutFront'],p)+C*M(r['bezoutNorm'],p)==M([1],p)
  print('double',k,'all 379 literal inner norm values and supplied unit Bezout identity verified directly')
 print('no root-at-infinity assumption on any physical slope or original diagonal')
