"""Independent specialized two-step scalar determinants in a fresh non-Fourier characteristic."""
from cover import inputs,old,fields
from pathlib import Path
from flint import nmod_poly as F,nmod_mpoly_ctx as MF
from hashlib import sha256
import sys
def run(f):
 src=f.read_bytes();assert sha256(src).hexdigest()=='3c47a7919cd7e2363d632fdd59bb019f625d780f1ed5d7f77ac2ed462154ccf8';p=65521;h=F([int(s,16)%p for s in src.splitlines()],p);(e,e1,f80,z),d=inputs();i=old.sparse(e.resultant(z,2));_,nc=old.reparam(i);_,dc=old.reparam(d);scale=pow(pow(2,42,p)*pow(dc,-1,p)%p,117,p)*pow(pow(2,253,p)*pow(nc,-1,p)%p,18,p)%p
 M=MF.get(('v','x'),p)
 def ev(t,y):
  ds=t.to_dict();a={};powers=[pow(y,t,p)for t in range(max(i for i,j,k in ds)+1)]
  for(i,j,k),c in ds.items():a[j,k]=a.get((j,k),0)+int(c)*powers[i]
  return M.from_dict({ij:t%p for ij,t in a.items()})
 qd=18;qr=117
 for gg in range(1,25):
  a,b=ev(e,gg),ev(z,gg);assert a.degrees()[1]==3 and b.degrees()[1]==8;z0=a.resultant(b,1);d0=F([sum(t*pow(gg,i,p)for(i,h),t in d.items()if h==j)for j in range(qd+1)],p);rr=F([int(z0.to_dict().get((j,0),0))for j in range(qr+1)],p);a,b=d0.degree(),rr.degree();v=0 if a<0 or b<0 or(a<qd and b<qr)else int(d0.resultant(rr))*pow(int(d0.leading_coefficient()),qr-b,p)*pow(int(rr.leading_coefficient()),qd-a,p)*(-1 if (qd-a)*qr%2 else 1)
  assert (scale*v-int(h(2*gg)))%p==0
 for pp in (65537,786433):
  K=MF.get(('g','v','x'),pp);red=lambda f:K.from_dict({a:int(b)%pp for a,b in f.to_dict().items()})
  for a,b,G,V in ((e1,z,389,189),(e,f80,296,171)):
   assert (a.degrees()[2],b.degrees()[2])==(3,8) and V==3*b.degrees()[1]+8*a.degrees()[1]
   x1,y1=red(a),red(b);assert x1.degrees()==a.degrees() and y1.degrees()==b.degrees()
   assert x1.resultant(y1,2).degrees()[:2]==(G,V)
 print('both companion pairs preserve both source tridegrees and attain original inner v-caps 189,171 at both controls')
 print('24 independent specialized x-then-v scalar determinants at non-NTT prime 65521 match reconstructed whole-integer norm in the rescaled diagonal')
if __name__=='__main__':run(Path(sys.argv[1])/'residues/norm.hex')
