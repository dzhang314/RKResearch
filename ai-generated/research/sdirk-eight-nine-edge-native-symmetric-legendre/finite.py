"""Generate the remaining constant-diagonal checks, collector, and physical consequence."""
from pathlib import Path
import hashlib,sys
d=Path(sys.argv[1]);starter='SDIRK8ValuationLegendre'
def write(stem,im,body,more=''):
 name=starter+stem
 src='module\n\n'+''.join('public import RKCert.ReviewedNative.'+im0+'\n'for im0 in im)+more+'\n@[expose] public section\nnamespace RKResearch.Certified.Graded.DepthNine.Legendre.Packed\nopen IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid IntegerPolyRootReplay.Kronecker\nopen Expressions Tensor RegularClock.KroneckerSource\n\n'+body+'\n\nend RKResearch.Certified.Graded.DepthNine.Legendre.Packed\n'
 (d/(name+'.lean')).write_text(src);return hashlib.sha256(src.encode()).hexdigest()+' '+name+'\n'
rs=[]
for i in range(22):
 rs.append(write('Gate%02d'%i,[starter+'Size22'],f'''set_option maxRecDepth 4096 in
theorem gate{i} : check 59 base (slice {i} left) (slice {i} (right coefficients))=true := by decide'''))
for lo,hi in [(0,6),(7,13),(14,21)]:
 print(lo,'..',hi,hashlib.sha256(''.join(rs[lo:hi+1]).encode()).hexdigest())
body='''theorem all_gates (i : Fin 23) :
    check 59 base (slice (i.val:ℤ) left) (slice (i.val:ℤ) (right coefficients))=true := by
  fin_cases i
'''+''.join('  · exact gate'+str(i)+'\n'for i in range(23))+'''
theorem full_identity {K : Type*} [Field K] [CharZero K] (g u v : K) :
    rawCofactor g u v=1024*g^6*(u-v)*guard u*guard v*tensorValue g (u+v) (u*v) coefficients :=
  identity_of_grid g u v (fun i=>of_check u v (all_gates i))'''
print(write('Universal',[starter+'Gate%02d'%i for i in range(23)],body,'import Mathlib.Tactic.FinCases\n').strip())
