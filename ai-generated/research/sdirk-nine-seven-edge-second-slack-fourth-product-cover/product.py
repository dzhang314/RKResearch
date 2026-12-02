"""Complete local reduction of the exact original trivariate pencil; degree 3584 for the first iterated projection."""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
from flint import nmod_poly as P,nmod_mpoly_ctx as CT
import original

@lru_cache(None)
def orig():return original.original()
def field(p,q,order):
 C,v,A,M,b,red=orig();E=CT.get(('z','x','w'),p);z,x,w=E.gens();DQ=P(original.D,p)
 assert DQ.degree()==8 and DQ(q)==0 and DQ.derivative()(q)
 us=sorted(int(i)for i,e in P([-1,-2,1],p).roots()if e==1);assert len(us)==2;u=us[order]
 def read(f):
  dic={}
  for (s,i,j,k,l),co in f.terms():
   den=int(co.denominator);assert den%p;v=int(co.numerator)*pow(den,-1,p)*pow(q,i,p)*pow(u,s,p);kk=(j,k,l);dic[kk]=(dic.get(kk,0)+v)%p
  return E.from_dict(dic)
 D=read(b['y'][1]);assert D.degrees()==(1,0,0);M=[read(f).compose(z,x,D*w)for f in M];A=[[read(f).compose(z,x,D*w)for f in row]for row in A]
 d=D.to_dict();d1=int(d[(1,0,0)]);d0=int(d.get((0,0,0),0));r0=-d0*pow(d1,-1,p)%p
 return E,u,M,A,r0
def digest(ms):
 h=sha256()
 for m in ms:
  for (j,k,l),c in sorted(m.to_dict().items()):h.update(f'{j},{k},{l}:{int(c)};'.encode())
  h.update(b'|')
 return h.hexdigest()
def projections(p,q,order):
 C,u,m,rows,droot=field(p,q,order);E=CT.get(('z','w'),p)
 pairs=[(m[0],m[1]),(m[8]+m[12],m[13]+m[9]),(m[2]+m[5],m[6]+m[14]),(m[9]+m[14],m[1]+m[11]),(m[0]+m[5]+m[8],m[4]+m[13]+m[2])]
 pr=[]
 for i,(f,g)in enumerate(pairs):
  assert f.degrees()[1:]==g.degrees()[1:]==(4,4);r=f.resultant(g,'x');coeff=r.to_dict();assert all(k==0 for(j,k,l)in coeff);s=E.from_dict({(j,l):a for (j,k,l),a in coeff.items()});assert s.degrees()==(72 if i<=2 else 80,32)
  pr.append(s)
 return u,m,rows,droot,pr
def uni(a,p):
 d=a.to_dict();assert all(k==0 for k,l in d)
 return P([int(d.get((0,i),0))for i in range(a.degrees()[1]+1)],p)
def first(p,q,order,verbose=True):
 u,m,rows,z0,pr=projections(p,q,order);X=P([0,1],p);w32=[]
 for r in(pr[0]+pr[1],pr[1]):
  d=r.to_dict();g=P([int(d.get((i,32),0))for i in range(73)],p);quot,rem=divmod(g,(X-z0)**32);assert g.degree()==72 and rem.is_zero()and quot(z0)
  w32.append((int(g[72]),int(quot(z0))))
 f=uni(pr[0].resultant(pr[1],'z'),p);assert f.degree()==3584 and f[0]
 if verbose:
  print('original reductions',p,q,'donor',u,'all 15 coefficient digest',digest(m))
  print('D root',z0,'top z-leading/exact residual-at-root pairs',w32,'principal full degree',f.degree(),'constant',int(f[0]),'leading',int(f.leading_coefficient()),'coefficient digest',sha256(bytes(map(int,f))).hexdigest())
 return f,(u,m,rows,z0,pr)
if __name__=='__main__':
 for p,q in((191,138),(233,35)):
  a,firstphase=first(p,q,0);b,secondphase=first(p,q,1);assert a==b
