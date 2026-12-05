module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawCofactorDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSqrt2Eliminant
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The exact upper degree in the opposite opening survives
the already checked oriented finite section. The actual
padded determinant therefore has fixed sizes 18 and 252. -/
namespace RKResearch.Certified.IntegerPolyRootReplay
open Polynomial

theorem eval_X_coeff {R : Type*} [CommRing R] (p : ZP) (i : ℕ) :
    (IntegerPolyRootReplay.eval p (X:R[X])).coeff i=(p.getD i 0:R) := by
  induction p generalizing i with
  | nil=>rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih=>
    have ca : (a:R[X])=C (a:R) := (Polynomial.C_eq_intCast (R:=R) a).symm
    cases i with
    | zero=>rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ j=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih j

end RKResearch.Certified.IntegerPolyRootReplay

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial IntegerPolyRootReplay

private theorem i3_last_digit : G1Receipt.i3Blocks.flatten.getD 252 0=585 := by
  let L:=G1Receipt.i3Blocks
  have split : L.flatten=(L.take 7).flatten++(L.drop 7).flatten := by
    rw [←List.flatten_append,List.take_append_drop]
  have len : (L.take 7).flatten.length=224 := by
    rw [List.length_flatten]; decide
  change L.flatten.getD 252 0=585
  rw [split,List.getD_append_right (L.take 7).flatten (L.drop 7).flatten 0 252
    (by rw [len];decide),len]; decide

theorem actual_I3_g1_degree_leading :
    (archiveOppositeI3 (1:ZMod 1031) 559).natDegree=252 ∧
      (archiveOppositeI3 (1:ZMod 1031) 559).leadingCoeff=(585:ZMod 1031) := by
  have h : (archiveOppositeI3 (1:ZMod 1031) 559).coeff 252=(585:ZMod 1031) := by
    rw [G1Samples.archive_opposite_I3_eq_receipt,G1Receipt.receiptI3,eval_X_coeff,i3_last_digit]; rfl
  have nz : (archiveOppositeI3 (1:ZMod 1031) 559).coeff 252≠0 := by
    rw [h]
    decide
  have deg := natDegree_eq_of_le_of_coeff_ne_zero archive_opposite_I3_g1_natDegree_le nz
  exact ⟨deg,by rw [←coeff_natDegree,deg,h]⟩

namespace Sqrt2Section
open ArchiveQ0

private theorem nat_two_nonsquare (n : ℕ) : (2:ℕ)≠n*n := by
  intro h
  have no : ∀ a : ZMod 4,(2:ZMod 4)≠a*a := by decide
  let f : ℕ→+*ZMod 4 := Nat.castRingHom _
  exact no (f n) (by simpa only [map_ofNat,map_mul] using congrArg f h)

local instance : Zsqrtd.Nonsquare 2 := ⟨nat_two_nonsquare⟩
local instance : IsDomain Base := by
  let : NoZeroDivisors Base := ⟨Zsqrtd.eq_zero_or_eq_zero_of_mul_eq_zero (d:=2)⟩
  exact NoZeroDivisors.to_isDomain _

private theorem first_rear_guard_live : rearGuard (C firstOpening : Base[X])≠0 := by
  intro bad
  have h : atOne (C firstOpening)=559 := by simp [atOne,residue_firstOpening]
  have mapped : rearGuard (559:ZMod 1031)=0 := by
    have e := congrArg atOne bad
    simpa only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat,map_zero,h] using e
  exact (show rearGuard (559:ZMod 1031)≠0 by decide) mapped

theorem symbolic_I3_degree : symbolicI3.natDegree=252 := by
  have upper : symbolicI3.natDegree≤252 :=
    archive_opposite_I3_X_degree_le (X:Base[X]) (C firstOpening) X_ne_zero first_rear_guard_live
  have sectionDegree : (symbolicI3.map atOne).natDegree=252 := by
    rw [sqrt2_g1_section.2]
    exact actual_I3_g1_degree_leading.1
  refine le_antisymm upper ?_
  rw [←sectionDegree]
  exact natDegree_map_le

/-- This is the existing symbolic eliminant, not another
projection or an identification of its diagonal degree. -/
theorem diagonalEliminant_fixed_size :
    diagonalEliminant=symbolicS.resultant symbolicI3 18 252 := by
  rw [diagonalEliminant,symbolic_I3_degree]

end Sqrt2Section
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
