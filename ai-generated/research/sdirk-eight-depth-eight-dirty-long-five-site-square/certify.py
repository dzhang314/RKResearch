"""Original collision-safe signed square, with strict factors kept separate from clock coincidence."""
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-eight-long-prefix-mass-calibration'));from prefix import data,mul,mu,digest
from flint import fmpz_mpoly_ctx as ZZ
from math import prod
def rows():
 (g,v,x,a,q,b,rh,rk),ys,late,k,f,fr=data();mom=fr[0][0];kkr=prod(a-q*t for t in ys);kks=prod(b-q*t for t in ys)
 # q² times the true cubic divided difference, directly at all r,s, including r=s.
 kdiff=a*a+a*b+b*b+(a+b)*q*k[2]+q*q*k[1];assert kkr-kks==(a-b)*kdiff
 mr=mu(mom,mul(k,[-b,q]));ms=mu(mom,mul(k,[-a,q]));er=mu(mom,mul(f,[-a,q]));es=mu(mom,mul(f,[-b,q]));var=mu(mom,mul(f,f));tk=mu(mom,k);tf=mu(mom,f)
 div=q**3*var*mr*ms-kdiff*ms*es**2+kks*tk*es**2-kks*mr*tf*(er+es)
 # Original q⁶-cleared, undivided two-site equality, not a reduced resultant.
 un=(a-b)*q**3*var*mr*ms-kkr*ms*es**2+kks*mr*er**2
 assert un==(a-b)*div and mr-ms==(a-b)*tk and es-er==(a-b)*tf
 K=ZZ.get(('g','v','x'));gg,vv,xx=K.gens();I=K.from_dict({ij:int(y)for ij,y in div.to_dict().items()});assert all(t.denominator==1 for t in div.to_dict().values());cont=I.content();I=I//cont
 fs=I.factor()[1];print('exact whole divided square, tridegrees/factors:',[(list(map(int,z.degrees())),int(n))for z,n in fs],flush=True)
 F=next(z for z,n in fs if z.degrees()[2]==8);rem,rr=divmod(I,F);assert rr.is_zero();print('other exact factor',str(rem),'rational content',str(cont),'F',len(F.to_dict()),digest(F),flush=True)
 return F,rem,int(cont)
if __name__=='__main__':rows()
