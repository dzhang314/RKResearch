module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1SparseRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawR2
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Dispatch the three scalar projections of the existing actual
center-one column circuit. A supplied signed packing check is
interpreted modulo 1031 through the actual PointField map. No
coefficient or check is evaluated in this module. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveIntegerWedge NormalizedTable
open VerticalCenter2Coefficients (prime_int_zero)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneEntryExpr (i : Fin 4) (j : Fin 3) : Expr :=
  let p:=centerOneColumnExpr (559:ℤ) i
  ![p.a,p.b,p.c] j

theorem actual_center_one_entry_read {R : Type*} [CommRing R]
    (g : R) (i : Fin 4) (j : Fin 3) :
    normalizedEntry g (559:R) (1:R) i j=Packing.read g (centerOneEntryExpr i j) := by
  have h := actual_center_one_column_expr g (559:ℤ) i
  have e := congrArg (fun c : Segre.Col R=>columnEntry c j) h
  have q : columnEntry (readColumn g (centerOneColumnExpr (559:ℤ) i)) j=
      Packing.read g (centerOneEntryExpr i j) := by fin_cases j <;> rfl
  simpa only [normalizedEntry,Int.cast_ofNat] using e.symm.trans q

/-- Reuse one bounded exact integer carry for one actual entry.
The target does not require a root of the recorded complement. -/
theorem actual_center_one_entry_of_carry {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (i : Fin 4) (j : Fin 3) (r c : ZP) {B : ℕ}
    (check : equalCheck B (centerOneEntryExpr i j)
      (.plus (.atom r) (.coeff 1031 (.atom c)))=true) :
    normalizedEntry g (559:R) (1:R) i j=eval r g := by
  rw [actual_center_one_entry_read]
  simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
