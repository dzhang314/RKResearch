"""Combine the 25 coefficient equations and 25 right-inverse equations. All
matrix multiplication and determinant arguments occur over a commutative ring."""
from pathlib import Path
import sys
def write(dst):
 rel='RKCert.ReviewedNative.'
 ns='RKResearch.Certified.Graded.GuardedSquare'
 s='module\n\n'+''.join(f'public import {rel}SDIRK8GuardedSquareRead{i}\n'for i in range(5))+'''import Mathlib.Tactic.FinCases

@[expose] public section
namespace '''+ns+'''
open ScalarFibreReduction.Guarded

theorem value {R : Type*} [CommRing R] (u : Fin 13→R) (i j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) i j=(code i j).value u:=by
  fin_cases i
'''+''.join(f'  · exact row{i} u j\n'for i in range(5))+'\nend '+ns+'\n';(dst/'SDIRK8GuardedSquareRead.lean').write_text(s)
 for nn in ['One','Two']:
  pre='SDIRK8Guarded'+nn+'Square';ns=f'RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}.GuardedInverse'
  def head(deps):return 'module\n\n'+''.join('public import '+rel+n+'\n'for n in deps)+'''import Mathlib.Tactic.FinCases
@[expose] public section
namespace '''+ns+f'''
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.{nn}
local notation "val" => IntegerPolyRootReplay.eval
'''
  def save(n,s):(dst/(pre+n+'.lean')).write_text(s+'\nend '+ns+'\n')
  for i in range(5):
   ds=[pre+k+str(i)+str(j)for k in ['Entry','Dot']for j in range(5)]
   s=head(ds)+f'''
theorem entryRow{i} {{R : Type*}} [CommRing R] (z : R) (hp : (1009:ℤ)=1009) (char : (1009:R)=0)
    (root : val diagonal z=0) (j : Fin 5) :
    (code {i} j).value (fun k=>val (input k) z)=val (matrixValue {i} j) z:=by
  fin_cases j
'''
   # hp deliberately not needed: char is transported via Int.cast_ofNat rather than
   # assuming DivInvMonoid operations in the quotient.
   s=s.replace(' (hp : (1009:ℤ)=1009)','')
   for j in range(5):
    k=str(i)+str(j);s+=f'  · rw [←Term.at_residue]\n    exact entry{k}Witness.identifies entry{k}Check z (by simpa only [Int.cast_ofNat] using char) root\n'
   s+=f'''
theorem dotRow{i} {{R : Type*}} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0)
    (j : Fin 5) :
    ((matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))) {i} j=(1 : Matrix (Fin 5) (Fin 5) R) {i} j:=by
  rw [←product_value]
  fin_cases j
'''
   for j in range(5):
    k=str(i)+str(j);s+=f'  · have h:=dot{k}Witness.identifies dot{k}Check z (by simpa only [Int.cast_ofNat] using char) root\n    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h\n'
   save('Row'+str(i),s)
  s=head([pre+'Row'+str(i)for i in range(5)]+['SDIRK8GuardedSquareRead'])+'''
theorem has_right_inverse {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0) :
    (matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))=1:=by
  ext i j
  fin_cases i
'''+''.join(f'  · exact dotRow{i} z char root j\n'for i in range(5))+'''
theorem matrix_is_unit {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0) :
    let u:=fun k=>val (input k) z
    IsUnit (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det:=by
  let u:=fun k=>val (input k) z
  have h : FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)=matrixValue.map (fun p=>val p z):=by
    ext i j
    rw [GuardedSquare.value]
    fin_cases i
'''+''.join(f'    · exact entryRow{i} z char root j\n'for i in range(5))+'''  change IsUnit (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det
  rw [h]
  exact det_unit _ _ (has_right_inverse z char root)
'''
  save('Unit',s)
if __name__=='__main__':write(Path(sys.argv[1]))
