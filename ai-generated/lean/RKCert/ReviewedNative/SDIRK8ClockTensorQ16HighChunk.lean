module

public import RKCert.ReviewedNative.SDIRK8ClockTensorShiftedAccumulator
public import RKCert.ReviewedNative.SDIRK8ValuationClockP16
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The next original canonical band has just three inner
atoms. Its signed heads are read directly from q16, and the
highest three outer offsets can be collected without evaluating
or summing any of the other sixteen bands. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial RegularClock
open IntegerPolyRootReplay (ZP)

def canonicalQ16Atom (j : Fin 3) : ZP := SymmetricSource.q16.getD j.val []

def q16OriginalHeads : Fin 3 → Fin 4 → ℤ :=
  ![![876720,-236032896,30534201280,-2529272177024],
    ![-999648,275150400,-36430958400,3092177830848],
    ![283296,-79691776,10795332800,-938521686144]]

theorem q16_original_head (j : Fin 3) (d : Fin 4) :
    (canonicalQ16Atom j).getD d.val 0=q16OriginalHeads j d := by
  fin_cases j <;> fin_cases d <;> rfl

private theorem q16_original_atoms : SymmetricSource.q16=
    [canonicalQ16Atom 0,canonicalQ16Atom 1,canonicalQ16Atom 2] := rfl

variable {R : Type*} [CommRing R]

/-- Exact q16 triangular slots at outer offset 16, with the
original three independent signed inner contributions. -/
theorem canonical_q16_chart_coefficient (u c : R) (n k : Fin 4) (hk : k.val≤n.val) :
    let j : Fin 4:=⟨n.val-k.val,(Nat.sub_le _ _).trans_lt n.isLt⟩
    (((shiftedStockTensor u c 16 [SymmetricSource.q16]).comp (C (X:R[X])*X)).coeff k.val).coeff n.val=
        (q16OriginalHeads 0 j:R)*shiftedAtomWeight u c 16 0 k.val+
        ((q16OriginalHeads 1 j:R)*shiftedAtomWeight u c 16 1 k.val+
         (q16OriginalHeads 2 j:R)*shiftedAtomWeight u c 16 2 k.val) := by
  dsimp only
  rw [shifted_stock_tensor_chart_coeff _ _ _ _ _ hk]
  let j : Fin 4:=⟨n.val-k.val,(Nat.sub_le _ _).trans_lt n.isLt⟩
  change shiftedTensorCoeffSum u c k.val j.val 16 [SymmetricSource.q16]=_
  rw [q16_original_atoms]
  simp only [shiftedTensorCoeffSum,shiftedInnerCoeffSum,add_zero]
  rw [q16_original_head 0 j,q16_original_head 1 j,q16_original_head 2 j]

variable {K : Type*} [Field K]

/-- The canonical high chunk with offsets 16, 17, and 18. No
claim is made about the low slots of the remaining tensor. -/
theorem shifted_stock_high_three_bands (u c : K) :
    shiftedStockTensor u c 16 [SymmetricSource.q16,SymmetricSource.q17,SymmetricSource.q18]=
      shiftedStockTensor u c 16 [SymmetricSource.q16]+
        (canonicalQ17QuadShift u c+canonicalQ18QuadShift u c) := by
  calc
    _ = shiftedStockTensor u c 16 [SymmetricSource.q16]+
        shiftedStockTensor u c 17 ([SymmetricSource.q17]++[SymmetricSource.q18]) :=
      shifted_stock_tensor_append u c 16 [SymmetricSource.q16] ([SymmetricSource.q17]++[SymmetricSource.q18])
    _ = _ := congrArg (fun Z=>shiftedStockTensor u c 16 [SymmetricSource.q16]+Z)
      (shifted_stock_tensor_append u c 17 [SymmetricSource.q17] [SymmetricSource.q18])

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
