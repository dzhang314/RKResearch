"""Original integer four-slot binary projection and opposite-end cubic/twelve resultant."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from math import factorial
from functools import lru_cache
from flint import fmpz_poly as Z,fmpz_mpoly_ctx as M,nmod_poly as P
import json,hashlib,os
R=Path(__file__).resolve().parent
m=SourceFileLoader('rawmaps',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/word_matrix.py')).load_module();q=SourceFileLoader('op',str(R.parent/'sdirk-eight-depth-eight-two-ended-accelerated-quadratics/model.py')).load_module()
def donor(g):return [-2*g**3,6*g**2,-10*g,6]
def cv(g,inp,slots,first):
 @lru_cache(None)
 def read(w):return sum((40320//factorial(i+1))*x for i,x in enumerate(q.spin(inp,w,g)))
 def mom(marks):
  z={}
  for bits in product((0,1),repeat=len(marks)):
   w=['N']*slots;mask=0
   for (j,i),b in zip(marks,bits):assert w[j]=='N';w[j]='I' if b else 'C';mask|=b<<i
   z[mask]=(-1)**sum(bits)*read(''.join(w))
  return z
 def cut(l,r):
  l=[(i-first,i) for i in l];r=[(i-first-1,i) for i in r];a,b=mom(l+r),{i|j:u*v for i,u in mom(l).items() for j,v in mom(r).items()};return {k:read('N'*slots)*z-b[k] for k,z in a.items()}
 return cut

def project():
 g=m.X;cut=cv(g,donor(g),4,0);a=([m.zero,m.one],[m.one,m.zero]);c=m.mov(cut([0],[2]),0,2,a);d=m.mov(cut([0],[3]),0,3,a);b=m.mov(cut([1],[3]),3,1,d);A=[a,b,c,d]
 f=m.apply(cut([0],[2,3]),A,[0,2,3]);h=m.apply(cut([0,1],[3]),A,[0,1,3]);return m.R3(f,h)

def opposite():
 K=M.get(('g','v'));g,v=K.gens();one=K.constant(1);zero=K.constant(0);cut=cv(g,q.head(g,v),5,0)
 def affine(ids):
  F=cut([0],ids);return [sum(w*(1-g)**sum((mask>>i)&1 for i in ids) for mask,w in F.items() if (mask&1)==a) for a in (0,1)]
 (u,z),(a,b)=affine([2]),affine([2,3]);F=a*z-b*u
 qt=q.spin(donor(g),'NN',g);S=sum(a*b*(40320//factorial(i+j+1)) for i,a in enumerate(qt) for j,b in enumerate(q.head(g,v)))
 assert tuple(S.degrees())==(7,3) and tuple(F.degrees())==(19,12)
 d=S.resultant(F,1).to_dict();assert all(j==0 for i,j in d);return Z([d.get((i,0),0) for i in range(1+max(i for i,j in d))])

def prim(v):return (v if v.leading_coefficient()>0 else -v)//v.content()
def sha(v):return hashlib.sha256((';'.join(map(str,v))+';').encode()).hexdigest()
def data():
 x=m.X;a=prim(project());b=prim(opposite());assert (a.degree(),b.degree())==(204,118)
 G=prim(a.gcd(b));assert G==x**28;F=a//x**36;H=b//x**28;assert F*x**36==a and H*x**28==b and F[0] and H[0]
 print('original four-slot binary resultant degree 204 SHA',sha(a));print('original opposite cubic/twelve resultant degree 118 SHA',sha(b));print('exact primitive common gcd g^28; individual original powers 36 and 28')
 for n in (101,103,107,109,113,127):
  h=P([int(z)%n for z in F],n);k=P([int(z)%n for z in H],n);D,u,v=h.xgcd(k)
  if h.degree()==168 and k.degree()==90 and D==1:break
 else:raise AssertionError
 assert h*u+k*v==1
 print('independent full-degree residue Bezout for the strict factors at',n,'degrees',h.degree(),k.degree());return dict(p=n,F=list(map(int,h)),H=list(map(int,k)),U=list(map(int,u)),V=list(map(int,v)))
if __name__=='__main__':
 d=json.dumps(data(),sort_keys=True,separators=(',',':'))+'\n';f=R/'receipt.json'
 if os.environ.get('RK8_EMIT')=='1':f.write_text(d)
 else:assert f.read_text()==d
