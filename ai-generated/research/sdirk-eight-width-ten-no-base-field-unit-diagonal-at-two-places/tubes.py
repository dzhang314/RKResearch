"""Complete common projective pair support, then an original-field cone at the one-sixth collision."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent;SIX=HERE.parent/'sdirk-eight-width-ten-six-projective-residue-obstructions';sys.path.insert(0,str(SIX))
from six import make,alltests,F,reduce,projected
from flint import nmod_mpoly_ctx as M,fq_default_poly_ctx as KP
from math import gcd,comb
from collections import defaultdict
import numpy as np
from necessary import so
PS=(786433,1179649)
def at(d,p,g,rev):
 w=defaultdict(int);pw=[pow(g,i,p)for i in range(d.degrees()[0]+1)];K=M.get(('x','y'),p)
 for (i,j,k),v in d.to_dict().items():w[(int(k),int(j))if rev else(int(j),int(k))]+=pw[int(i)]*(int(v)%p)
 return K.from_dict({k:z%p for k,z in w.items()})
def project(x,y,p):
 t=x.resultant(y,1).to_dict();assert all(not j for i,j in t);return F([int(t.get((i,0),0))for i in range(1+max((i for i,j in t),default=-1))],p)
def fibre(W,p,g,rev):
 ds=[at(d,p,g,rev)for d in W];key=[t.to_dict()for t in ds];deg=[max(j+k for i,j,k in d.to_dict())for d in W];top=[F([int(t.get((i,n-i),0))for i in range(n+1)],p)for t,n in zip(key,deg)]
 assert any(t.degree()==n for t,n in zip(top,deg));assert reduce(lambda x,y:x.gcd(y),top).is_one()
 a,b,*hs=ds;z=project(a,b,p)
 for t in hs:
  for k in((a,b)if not rev else(b,a)):
   if z.is_one():break
   z=z.gcd(project(k,t,p))
  if z.is_one():break
 assert not z.is_zero();pts=[]
 for f,m in z.factor()[1]:
  K=so.oldf.openfield(f,p);s=so.oldf.coord(K,f,p);P=KP(K);ts=[]
  for d in key:
   a=[K(0)]*(1+max((j for i,j in d),default=-1));sp=[s**i for i in range(1+max((i for i,j in d),default=-1))]
   for(i,j),c in d.items():a[j]+=sp[i]*int(c)
   ts.append(P(a))
  ex=reduce(lambda x,y:x.gcd(y),ts);assert not ex.is_zero()
  for h,e in ex.factor()[1]:
   assert f.degree()==h.degree()==1
   ll=[int(v.to_list()[0])if not v.is_zero()else 0 for v in(s,-h[0])];pts.append(tuple(reversed(ll))if rev else tuple(ll))
 return sorted(set(pts))
def initial(d,n):
 # Multiply the full Taylor expansion in (γ−1/6,σ−4,π−4) by 6^degγ(d).
 D=d.to_dict();M=d.degrees()[0];r={}
 for a in range(n+1):
  for b in range(n-a+1):
   e=n-a-b
   c=sum(int(v)*comb(i,a)*comb(j,b)*comb(k,e)*6**(M-i+a)*4**(j+k-b-e)for (i,j,k),v in D.items()if i>=a and j>=b and k>=e)
   if c:r[a,b,e]=int(c)
 return r
def jets(zs,reverse):
 rows=[]
 for t,d in zip(zs,(1,2,3)):
  assert all(not initial(t,n)for n in range(d));r=initial(t,d);h=reduce(gcd,r.values());assert h and all(h%p for p in PS);rows.append(({k:v//h for k,v in r.items()},d))
  print('exact first nonzero Taylor order, content at both places',d,h%PS[0],h%PS[1],flush=True)
 for p in PS:
  s=rows[0][0];x=F([0,1],p);o=F([1],p);X,Y=(o,x)if reverse else(x,o);c=s[0,0,1]%p;assert c;Z=-(s.get((1,0,0),0)*X+s.get((0,1,0),0)*Y)*pow(c,-1,p);hs=[];unit=False
  for row,d in rows[1:]:
   w=sum((v*X**i*Y**j*Z**k for(i,j,k),v in row.items()),F([],p));hs.append(w);unit|=w.degree()==d
  assert unit and hs[0].gcd(hs[1]).is_one();print('no projective tangent direction at the one-sixth collision',p,'binary degrees',[h.degree()for h in hs],'gcd 1 and excluded endpoint',flush=True)
def run(alt=False):
 w=make(alt);_,jj,qq=alltests(alt);e1,e2=jj[0][0],jj[1][0];ws=w+[e1,e2,qq[0][1]]
 for p in PS:
  h=F(projected(p)[2],p);x=F([0,1],p);q=h.gcd(x.pow_mod(p,h)-x);gs=sorted(-int(z[0])*pow(int(z[1]),-1,p)%p for z,m in q.factor()[1]if z.degree()==1);assert len(gs)==(10 if p==786433 else 7) and gs[0]==0
  for g in gs[1:]:
   a=fibre(ws,p,g,alt);assert a==([(4,4)]if 6*g%p==1 else[]);print('all nonzero base-field residues: entire projective support',p,g,a,flush=True)
 jets([w[0],w[1],e1],alt)
if __name__=='__main__':run('--literal'in sys.argv)
