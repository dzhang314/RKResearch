from flint import fmpq_mpoly_ctx as CT, fmpq_mpoly,fmpq,fmpq_poly
from pathlib import Path
import sys
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-second-slack-fourth-head-collisions-excluded'))
from pencil import rows,det,combinations
from hashlib import sha256

D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def original():
 C=CT.get(('u','q','z','x'));u,q,z,x=C.gens();Q=sum(v*q**i for i,v in enumerate(D));U=u**2-2*u-1;du=fmpq_poly(D)
 def red(v):
  if not isinstance(v,fmpq_mpoly):v=C.constant(v)
  a,b,_,_=v.degrees()
  if a>1:v=v%U
  if b>7:v=v%Q
  return v
 def iv(v):
  v=red(v);h=[0]*8
  for (s,i,j,k),t in v.terms():assert s==j==k==0;h[i]=t
  g,v1,_=fmpq_poly(h).xgcd(du);assert g==1;return C.from_dict({(0,j,0,0):t for j,t in enumerate(v1)if t})
 def sl(p,ax,idx):return C.from_dict({tuple(0 if i==ax else t for i,t in enumerate(k)):v for k,v in p.terms()if k[ax]==idx})
 def monicdiv(f,r):
  cs=[sl(f,2,i)for i in range(f.degrees()[2]+1)];out=[C.constant(0)]*(len(cs)-1);val=cs[-1]
  for i in range(len(cs)-2,-1,-1):out[i]=val;val=red(cs[i]+r*val)
  assert val.is_zero();res=sum(v*z**i for i,v in enumerate(out));assert red((z-r)*res)==f
  return res
 a,b=rows(q,u,z,x,fmpq,red,iv,pi=0);assert b['k0prime'].is_zero();sc=b['mu4'];mu4root=red(-sl(sc,2,0)*iv(sl(sc,2,1)));anchors=[u,2-u,2*q];cc=3*q
 out=[]
 for ix in combinations(range(6),4):
  d=det([a[j]for j in ix],red)
  factors=[cc]*sum(j<4 for j in ix)
  if 4 in ix:factors.append(mu4root)
  if 3 in ix:factors += [[u,2-u,2*q,z,cc,4*q][j]for j in ix if j!=3]
  for h in factors:d=monicdiv(d,h)
  assert d.degrees()[2:]==(10 if 3 in ix else 8,4);out.append(d)
 return C,(u,q,z,x),a,out,b,red
from flint import nmod_poly as P,nmod_mpoly_ctx
def proofs(verbose=True):
 C,v,a,ms,b,red=original(); assert [m.degrees()[2:]for m in ms]==[(10 if 3 in ix else 8,4)for ix in combinations(range(6),4)]
 orig_hash=sha256()
 for f in ms:
  for e,c in sorted(f.terms()):orig_hash.update((str(e)+':'+str(c)+'\n').encode())
 if verbose:
  print('original exact Q[q,u]/(D,u²−2u−1): 15 sets of monic divisors reconstructed; z,x degrees',[m.degrees()[2:]for m in ms])
  print('whole original normalized minors SHA256',orig_hash.hexdigest())
 cert=[]
 for p,q in ((191,138),(233,35)):
  d=P(D,p);assert d.degree()==8 and not d(q)and d.derivative()(q);ss=sorted(int(n)for n,m in P([-1,-2,1],p).roots()if m==1);assert len(ss)==2
  c=nmod_mpoly_ctx.get(('z','x'),p)
  def read(f,u):
   a={}
   for (l,i,j,k),t in f.terms():
    den=int(t.denominator);assert den%p;v=int(t.numerator)*pow(den,-1,p)*pow(q,i,p)*pow(u,l,p)
    a[j,k]=(a.get((j,k),0)+v)%p
   return c.from_dict(a)
  def uni(f):
   a=f.to_dict();assert all(k==0 for j,k in a)
   return P([int(a.get((j,0),0))for j in range(f.degrees()[0]+1)],p)
  cc=[]
  for u in ss:
   qq=[read(f,u)for f in (ms[0],ms[1],ms[8]+ms[12],ms[13]+ms[9])];assert [f.degrees()for f in qq]==[(10,4),(8,4),(8,4),(10,4)]
   R0,R1=[uni(qq[j].resultant(qq[j+1],'x'))for j in (0,2)];assert R0.degree()==R1.degree()==72;lc=[int(f.leading_coefficient())for f in(R0,R1)]
   r,s=[f*pow(t,-1,p)for f,t in zip((R0,R1),lc)];g,u0,v0=r.xgcd(s);assert g==P([1],p)and r*u0+s*v0==g
   unit=int(R0.resultant(R1));assert unit
   Y,de=b['y'];ay=read(Y,u);by=read(de,u);omega=read(b['mu4'],u);assert ay.degrees()==by.degrees()==omega.degrees()==(1,0);mx=int(uni(ay).resultant(uni(by)));assert mx
   phases=[list(map(int,f))for f in(r,s,u0,v0)];cc.append(phases)
   if verbose:print('place',p,q,'donor',u,'Moebius determinant',mx,'full leading degrees 72/72 units',lc,'raw 144x144 resultant',unit)
  assert cc[0]==cc[1];cert.append((p,cc[0]))
 return cert
if __name__=='__main__':proofs()
