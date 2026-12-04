"""Generate the remaining bounded fixed-first-ratio comparisons and their finite collector."""
from pathlib import Path
import sys,hashlib
D=Path(sys.argv[1]);N='SDIRK8ValuationClock'
normal="""module

public import RKCert.ReviewedNative.SDIRK8ValuationClockSize36

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
open IntegerPolyRootReplay.Kronecker KroneckerSource

set_option maxRecDepth 2048 in
theorem gate{n} : check 85 base (integralC {n}) (scaledC {n} coefficients)=true := by decide

end RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
"""
def name(n):return N+f'Gate{n:02d}'
receipt=[]
for n in range(36):
 s=name(n);f=D/(s+'.lean');f.write_text(normal.format(n=n));receipt.append(hashlib.sha256(f.read_bytes()).hexdigest()+' '+s+'\n')
for k in range(4):
 print(k*9,'..',k*9+8,hashlib.sha256(''.join(receipt[k*9:k*9+9]).encode()).hexdigest())
print('gate35',receipt[-1].strip())
imports=['SDIRK8ClockFirstRatioTensorDegree']+[name(i)for i in range(37)]
s='module\n\n'+''.join('public import RKCert.ReviewedNative.'+a+'\n'for a in imports)+'''
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
open IntegerPolyRootReplay.Kronecker KroneckerSource

theorem slice_certificates (i : Fin 37) :
    check 85 base (integralC (i.val:ℤ)) (scaledC (i.val:ℤ) coefficients)=true := by
  fin_cases i
'''+''.join('  · exact gate'+str(n)+'\n'for n in range(37))+'''
theorem full_clock_identity {K : Type*} [Field K] [CharZero K] (g u v : K) :
    integralCofactor g u v=10070523904*(integralGuard g u v)^3*tensorValue g (u+v) (u*v) coefficients := by
  apply all_of_slices
  intro i
  simpa only [original_value,scaledC_value,Int.cast_natCast] using (of_check g v (slice_certificates i))

end RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
'''
f=D/(N+'Universal.lean');f.write_text(s);print('universal',hashlib.sha256(f.read_bytes()).hexdigest())
