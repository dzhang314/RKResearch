module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionClockMatch
public import RKCert.ReviewedNative.IntegerKroneckerTransfer
import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-! The finite section keeps the original clock equation's
degree. The last existing receipt digit, not a dense symbolic
expansion, certifies its leading coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Receipt
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker

local instance : Nontrivial (ZMod 1031) := ⟨⟨0,1,by decide⟩⟩

private theorem last_horner_coeff {R : Type*} [CommRing R] (l : ZP) (a : ℤ) :
    (IntegerPolyRootReplay.eval (l++[a]) (X:R[X])).coeff l.length=(a:R) := by
  induction l with
  | nil =>
    change (((a:R[X])+X*0).coeff 0)=(a:R)
    rw [mul_zero,add_zero,← C_eq_intCast,coeff_C_zero]
  | cons b l ih =>
    change (((b:R[X])+X*IntegerPolyRootReplay.eval (l++[a]) X).coeff (l.length+1))=(a:R)
    rw [coeff_add,coeff_X_mul,ih]
    have hb : (b:R[X]).coeff (l.length+1)=0 := by
      rw [← C_eq_intCast,coeff_C_succ]
    rw [hb,zero_add]

theorem receipt_S_g1_degree_leading :
    receiptS.natDegree=18 ∧ receiptS.leadingCoeff=(405:ZMod 1031) := by
  let l := sBlocks.flatten.take 18
  have split : sBlocks.flatten=l++[405] := by
    change sBlocks.flatten=(sBlocks.flatten.take 18)++[405]
    decide
  have len : l.length=18 := by
    change (sBlocks.flatten.take 18).length=18
    decide
  have hcoeff : receiptS.coeff 18=(405:ZMod 1031) := by
    rw [receiptS,split,←len]
    simpa only [Int.cast_ofNat] using last_horner_coeff (R:=ZMod 1031) l 405
  have upper : receiptS.natDegree≤18 := (horner_degree _).trans (by decide)
  have lower : 18≤receiptS.natDegree := le_natDegree_of_ne_zero (by
    rw [hcoeff]
    decide)
  have hd := le_antisymm upper lower
  refine ⟨hd,?_⟩
  rw [←coeff_natDegree,hd,hcoeff]

theorem actual_S_g1_degree_leading :
    (archiveOppositeS (1:ZMod 1031) 559).natDegree=18 ∧
      (archiveOppositeS (1:ZMod 1031) 559).leadingCoeff=(405:ZMod 1031) := by
  rw [G1Tensor.archive_opposite_S_eq_receipt]
  exact receipt_S_g1_degree_leading

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Receipt
