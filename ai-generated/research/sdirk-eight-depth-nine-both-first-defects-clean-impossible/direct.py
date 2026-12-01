"""Literal rooted-word finite-axis reconstruction, both quadratic-base embeddings and each missing-sink location."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F
from functools import reduce,lru_cache
import json
R=Path(__file__).resolve().parent;old=SourceFileLoader('rootedP',str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def reading(p,u,v):
 g=F([0,1],p);front=old.B.tail(g,int(u),False);rear=old.B.tail(g,int(v),True)
 @lru_cache(None)
 def raw(w):return old.B.rawread(g,w)
 def checks(a,d):
  E=[[(w+'N',q)for w,q in front],[(w+z,q*c)for w,q in front for z,c in [('C',1),('I',-a)]]];O=[[('N'+w,q)for w,q in rear],[(z+w,q*c)for w,q in rear for z,c in [('C',-1),('I',1-d)]]]
  def mat(w):return [[sum((a*b*raw(s+w+t)for s,a in e for t,b in o),g*0)for e in E]for o in O]
  B,K,T=map(mat,['','C','N']);det=old.det;mix=lambda A:det([[w+k for w,k in zip(r,s)]for r,s in zip(A,T)])-det(A)-det(T)
  H=det([[w-(1-g)*k for w,k in zip(r,s)]for r,s in zip(K,B)])
  return [det(T),mix(B),mix(K),H]
 A,B,C,D=[checks(i,j)for i,j in [(0,0),(1,0),(0,1),(1,1)]];rows=[[w,x-w,y-w,z-x-y+w]for w,x,y,z in zip(A,B,C,D)]
 M=rows[:3];q=[(-1)**j*old.det([v[:j]+v[j+1:]for v in M])for j in range(4)];S,r=divmod(q[0]*q[3]-q[1]*q[2],g**12);assert r.is_zero()and S.degree()==42
 m0,m1,m2,m3=rows[-1];early=[2*g-1,(2+int(u))*g-1,(2+2*int(u))*g-1];mid=m0*q[0]**2+m1*q[0]*q[1]+m2*q[0]*q[2]+m3*q[1]*q[2]
 reg=[q[0]]+early+[q[1]-(1-g)*q[0],q[2]-g*q[0],mid]
 if u!=v:return S,reg,None
 a,b,c=M[0][0],M[0][1],M[0][3];d,e,f=M[1][0],M[1][1],M[1][3];assert b==M[0][2]and e==M[1][2];J=b*f-c*e;ss=c*d-a*f;tt=a*e-b*d
 # Physical clocks directly: a+d=ss/J, ad=tt/J. The exchange-linear determinant vanishes on a true root only if its norm is zero.
 x=m0*J+m2*ss+m3*tt;y=m1-m2;alt=[J]+early+[J*(1-g)**2-ss*(1-g)+tt,J*g*g-ss*g+tt,x*x+x*y*ss+tt*J*y*y]
 return S,reg,alt
def main():
 d=json.loads((R/'controls.json').read_text());idx={w['tag']:w for w in d}
 for w in d:
  for site in w['places']:
   p=site['p'];eq=w['tag']!='conjugate';base=F([-1,-2,1],p);us=base.roots();assert len(us)==2;Z=F([1],p);phi=F(w['P'],p);guards=[]
   for u,m in us:
    v=u if eq else (2-int(u))%p;S,rr,dd=reading(p,u,v);Z*=S
    guards.extend(dd if w['tag']=='same lost'else rr)
   full=F(idx['same lost']['P'],p)**2*F(idx['same regular']['P'],p) if eq else phi**2
   assert Z*int(full.leading_coefficient())==full*int(Z.leading_coefficient())and Z.degree()==84
   assert all(phi.gcd(f).is_one()for f in guards)
   print('rooted physical-clock recurrences',w['tag'],p,'complete axes of both ordinary root signs and all fourteen source/sink/central guards, without identifying the ordered fourth clocks')
if __name__=='__main__':main()
