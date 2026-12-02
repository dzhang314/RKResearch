from flint import fmpq_mpoly_ctx as CT, fmpq_mpoly,fmpq,fmpq_poly
from tau_pencil import rows,det,combinations
from hashlib import sha256

D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def original():
 C=CT.get(('u','q','z','x','tau'));u,q,z,x,tau=C.gens();Q=sum(v*q**i for i,v in enumerate(D));U=u**2-2*u-1;du=fmpq_poly(D)
 def red(v):
  if not isinstance(v,fmpq_mpoly):v=C.constant(v)
  a,b,_,_,_=v.degrees()
  if a>1:v=v%U
  if b>7:v=v%Q
  return v
 def iv(v):
  v=red(v);h=[0]*8
  for (s,i,j,k,l),t in v.terms():assert s==j==k==l==0;h[i]=t
  g,v1,_=fmpq_poly(h).xgcd(du);assert g==1;return C.from_dict({(0,j,0,0,0):t for j,t in enumerate(v1)if t})
 def sl(p,ax,idx):return C.from_dict({tuple(0 if i==ax else t for i,t in enumerate(k)):v for k,v in p.terms()if k[ax]==idx})
 def monicdiv(f,r):
  cs=[sl(f,2,i)for i in range(f.degrees()[2]+1)];out=[C.constant(0)]*(len(cs)-1);val=cs[-1]
  for i in range(len(cs)-2,-1,-1):out[i]=val;val=red(cs[i]+r*val)
  assert val.is_zero();res=sum(v*z**i for i,v in enumerate(out));assert red((z-r)*res)==f
  return res
 a,b=rows(q,u,z,x,fmpq,red,iv,tau);assert b['k0prime'].is_zero();sc=b['mu4'];mu4root=red(-sl(sc,2,0)*iv(sl(sc,2,1)));anchors=[u,2-u,2*q];cc=3*q
 out=[]
 for ix in combinations(range(6),4):
  d=det([a[j]for j in ix],red)
  factors=[cc]*sum(j<4 for j in ix)
  if 4 in ix:factors.append(mu4root)
  if 3 in ix:factors += [[u,2-u,2*q,z,cc,4*q][j]for j in ix if j!=3]
  for h in factors:d=monicdiv(d,h)
  cap=10 if 3 in ix else 8;assert d.degrees()[2:]==(cap,4,4) and max(j+l for (s,i,j,k,l),_ in d.terms())==cap;out.append(d)
 return C,(u,q,z,x,tau),a,out,b,red

if __name__=='__main__':
 from pathlib import Path
 prev=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-second-slack-fourth-head-collisions-excluded'/'pencil.py'
 assert Path(__file__).with_name('tau_pencil.py').read_text()==prev.read_text().replace('def rows(q,u,z,x,rat,red,inv,pi=0):','def rows(q,u,z,x,rat,red,inv,tau):').replace('S=[red(den*pi),-Y,den]','S=[red(tau),-Y,den]')
 C,gs,a,m,b,red=original();h=sha256()
 for f in m:
  for e,c in sorted(f.terms()):h.update((str(e)+':'+str(c)+'\n').encode())
 print('fully reconstructed 15 unrestricted scaled-fifth pencil minors over original Q[q,u]; maximum combined z+tau degrees per row set',[(f.degrees()[2:])for f in m],h.hexdigest())
