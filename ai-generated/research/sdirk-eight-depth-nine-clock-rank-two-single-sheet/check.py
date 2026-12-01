"""One original finite-fibre guard; exact Sylvester and independent rooted reconstruction."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,nmod_poly as F
from hashlib import sha256
import sys,json
D=Path(__file__).resolve().parent
V=D.parent/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves';S=SourceFileLoader('oneSheetRankInputs',str(V/'source.py')).load_module()
def pin():
 h=sha256((V/'SOURCE-SHA256SUMS').read_bytes()).hexdigest();r=sha256((V/'SHA256SUMS').read_bytes()).hexdigest();assert (h,r)==('1a9e6b497a94d84cd00bdbf081cf3dc4373d436c6b88bf566fb761312dc6c0af','3a131bd1d8c1d2b0de88ef1926513eec79a4c1ca04b169f2d89548aeda10efce');return h,r
def run(lit=False):
 if lit:hs=SourceFileLoader('oneSheetIndependentRank',str(V/'direct.py')).load_module().source()
 else:hs=S.inputs()
 e,f=hs[:2];K=S.A;g,s=K.gens()
 def section(z):
  a={}
  for(i,j,k),y in z.to_dict().items():a[i,j]=a.get((i,j),0)+y
  return K.from_dict(a)
 t=e.to_dict();assert e.degrees()==(16,9,9)and all(not j for i,j,k in t if k==9);l=Z([t.get((i,0,9),0)for i in range(17)])
 a,b=map(section,(e,f));m,n=a.degrees()[1],b.degrees()[1];assert(m,n)==(9,12)
 if lit:
  def tab(w):
   c=w.to_dict();return [Z([c.get((i,j),0)for i in range(w.degrees()[0]+1)])for j in range(w.degrees()[1]+1)]
  av,bv=map(tab,(a,b));u=m*b.degrees()[0]+n*a.degrees()[0];v=S.interpolate([S.syl(Z([s(k)for s in av]),Z([s(k)for s in bv]),m,n)for k in range(2,3+u)],2);print('complete independent integer sections',u+1,flush=True)
 else:
  h=a.resultant(b,1);c=h.to_dict();v=Z([c.get((i,0),0)for i in range(h.degrees()[0]+1)])
 norm=lambda x:x//(x.content() if x.leading_coefficient()>0 else -x.content());l,v=norm(l),norm(v)
 assert(l.degree(),v.degree(),l.gcd(v).degree())==(16,343,0)
 print('original leading and single full pi=1 companion degrees 16,343; exact gcd constant; primitive companion digest',sha256(repr(list(map(int,v))).encode()).hexdigest(),flush=True)
 ret=[]
 for p in (1009,1013):
  a,b=map(lambda q:F([int(h%p)for h in q],p),(l,v));assert a.degree()==16 and b.degree()==343 and a.gcd(b).is_one();ret.append([p,list(map(int,a)),list(map(int,b%a))])
 print('both eliminant degrees preserved and complete Bezout gcd one at 1009,1013; pinned original three-plane-factorization manifests',pin(),flush=True);return ret
if __name__=='__main__':
 v=json.dumps(run('--literal'in sys.argv),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(v)
 else:assert f.read_text()==v
