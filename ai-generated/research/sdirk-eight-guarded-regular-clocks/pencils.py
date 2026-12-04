"""Generate individual coefficient certificates for the original canonical
pencil. Equal literal bivariate lists share one certified computation."""
from hashlib import sha256
from pathlib import Path
import ast,re,os,sys,json
from flint import fmpz_poly as Z,nmod_poly as F
ROOT=Path(os.environ.get('RK_RATIO_LEAN',Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'))
GEN=Path(os.environ.get('RK_GUARD_RATIO_LEAN',ROOT))
keys=[('h00','hop',0,0,0),('h01','hop',0,1,0),('h10','hop',1,0,0),('h10a','hop',1,0,1),('h11','hop',1,1,0),('h11a','hop',1,1,1),('m00','mass',0,0,0),('m01','mass',0,1,0),('c00','clock',0,0,0),('c01','clock',0,1,0)]
def bool_(x):return ['false','true'][x]
def dat(path,key):return ast.literal_eval(re.search(r'^def '+key+r' : ZP\s*:=\s*(.*)$',path.read_text(),re.M)[1])
def pol(p):return '['+','.join(str(int(x))for x in p)+']'
def l1(z):return sum(abs(int(i))for i in z)
def lifts(z):return Z([int(k) for k in z])
def pdata(u):
 nn=['One','Two'][u-1]
 P=(ROOT/f'SDIRK8SinglePaid{nn}Data.lean').read_text()
 out={}
 for k,kind,i,j,a in keys:
  tag='.'+','.join([kind,bool_(i),bool_(j),bool_(a)])+' => '
  out[k]=ast.literal_eval(next(l.split(tag)[1]for l in P.splitlines()if tag in l).replace('.atom ',''))
  assert all(isinstance(c,list)for c in out[k])
 return out
def generate(u,dest,p=1009,mode='all'):
 nn=['One','Two'][u-1];data=pdata(u);seen={};kvs={}
 D=F([x%p for x in dat(ROOT/f'SDIRK8SingularProjection{nn}Data.lean','diagonal')],p)
 V=Z(dat(GEN/f'SDIRK8Guarded{nn}RatioValue.lean','oppositeValue'));dp=lifts(D)
 for name,kind,i,j,a in keys:
  v=data[name];key=str(v)
  if key in seen:kvs[name]=seen[key];continue
  seen[key]=name;kvs[name]=name
  E=Z([]);b=0
  for c in reversed(v):
   z=Z([i%p for i in c]);E=z+V*E;b=l1(z)+l1(V)*b
  e=F([int(t)%p for t in E],p);out=lifts(e%D);A,rem=divmod(F([int(k)%p for k in out-E],p),D);assert not rem
  A=lifts(A);j0=dp*A+E-out;J=j0//p;assert p*J==j0
  base=2**(l1(dp)*l1(A)+b+l1(out)+p*l1(J)+17).bit_length()
  target=f'{name}Residue';wit=f'{name}Witness';input_=f'(data{nn} .{kind} {bool_(i)} {bool_(j)} {bool_(a)})'
  stub=f'''module

public import RKCert.ReviewedNative.ScalarFibreGuardedBivariate
public import RKCert.ReviewedNative.SDIRK8Guarded{nn}RatioValue
public import RKCert.ReviewedNative.SDIRK8SinglePaid{nn}Data

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded
open Graded.VerticalSexticProjection.{nn}
local notation "val" => IntegerPolyRootReplay.eval

def {target} : ZP:={pol(out)}
def {wit} : Witness:=⟨{pol(A)},{pol(J)},{base}⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem {name}Reduced : {wit}.check 1009 diagonal {target} (plug oppositeValue {input_})=true:=by decide
theorem {name}Paired {{A K Q : Type*}} [CommRing A] [Field K] [CommRing Q]
    {{f : A→+*K}} {{q : A→+*Q}} (B : Context 1009 diagonal f q) (v : K)
    (ratio : Presented f q v (val oppositeValue B.residue)) :
    Presented f q (Bivariate.value B.physical v {input_}) (val {target} B.residue):=
  B.named_outer ratio {input_} {wit} {name}Reduced

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}
'''
  src=dest/f'SDIRK8Guarded{nn}Pencil{name.upper()}.lean'
  if mode=='all' or name==mode:src.write_text(stub)
 print('phase',u,'prime',p,'degree',D.degree(),'eight distinct exact bivariates cover ten required pencil coefficients')
 return kvs
if __name__=='__main__':
 dest=Path(sys.argv[1]);dest.mkdir(parents=True,exist_ok=True)
 for u in (1,2):generate(u,dest,mode=sys.argv[2]if len(sys.argv)>2 else 'all')
