module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityClock
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

@[expose] public section

/-! At reciprocal zero the actual normalized clock has exactly
three possible residue centers. Keep its original normalization,
including the scalar 912, rather than merely a matching root set. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial RegularClock
open RKResearch.Certified.PolynomialCapRead

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

noncomputable def infinityResidueFactor (R : Type*) [CommRing R] : R[X] :=
  C 912*X^12*(X-1)^3*(C 2*X-1)^3

theorem infinity_residue_factor_eval {R : Type*} [CommRing R] (v : R) :
    (infinityResidueFactor R).eval v=912*v^12*(v-1)^3*(2*v-1)^3 := by
  simp [infinityResidueFactor]

theorem infinity_residue_factor_cap (R : Type*) [CommRing R] :
    AtCap (infinityResidueFactor R) 18 ((912:R)*(2:R)^3) := by
  have hx : AtCap (X:R[X]) 1 (1:R) := X_read
  have ha : AtCap ((X:R[X])-1) 1 (1:R) := by
    simpa only [sub_zero] using PolynomialCapRead.sub hx
      (widen (PolynomialCapRead.one (R:=R)) (by decide : 0<1))
  have hb : AtCap (C (2:R)*X-1) 1 (2:R) := by
    simpa only [mul_one,sub_zero] using PolynomialCapRead.sub
      (PolynomialCapRead.const_mul (2:R) hx)
      (widen (PolynomialCapRead.one (R:=R)) (by decide : 0<1))
  have hp:=PolynomialCapRead.mul
    (PolynomialCapRead.mul (PolynomialCapRead.const_mul (912:R) (PolynomialCapRead.pow hx 12))
      (PolynomialCapRead.pow ha 3)) (PolynomialCapRead.pow hb 3)
  simpa [infinityResidueFactor] using hp

/-- Compare the actual diagonal-42 tensor slice with the
factor value, without expanding a polynomial representation. -/
def infinityFactorSample (n : ℕ) : Bool :=
  let v : ZMod 1031:=n
  decide (FrontClock.tensorDiagonalRead 42 (559+v) (559*v) SymmetricSource.coefficients=
    912*v^12*(v-1)^3*(2*v-1)^3)

private theorem infinity_factor_sample_00 : infinityFactorSample 0=true := by decide

private theorem infinity_factor_sample_01 : infinityFactorSample 1=true := by decide

private theorem infinity_factor_sample_02 : infinityFactorSample 2=true := by decide

private theorem infinity_factor_sample_03 : infinityFactorSample 3=true := by decide

private theorem infinity_factor_sample_04 : infinityFactorSample 4=true := by decide

private theorem infinity_factor_sample_05 : infinityFactorSample 5=true := by decide

private theorem infinity_factor_sample_06 : infinityFactorSample 6=true := by decide

private theorem infinity_factor_sample_07 : infinityFactorSample 7=true := by decide

private theorem infinity_factor_sample_08 : infinityFactorSample 8=true := by decide

private theorem infinity_factor_sample_09 : infinityFactorSample 9=true := by decide

private theorem infinity_factor_sample_10 : infinityFactorSample 10=true := by decide

private theorem infinity_factor_sample_11 : infinityFactorSample 11=true := by decide

private theorem infinity_factor_sample_12 : infinityFactorSample 12=true := by decide

private theorem infinity_factor_sample_13 : infinityFactorSample 13=true := by decide

private theorem infinity_factor_sample_14 : infinityFactorSample 14=true := by decide

private theorem infinity_factor_sample_15 : infinityFactorSample 15=true := by decide

private theorem infinity_factor_sample_16 : infinityFactorSample 16=true := by decide

private theorem infinity_factor_sample_17 : infinityFactorSample 17=true := by decide

private theorem infinity_factor_sample_18 : infinityFactorSample 18=true := by decide

private theorem infinity_factor_sample_all (i : Fin 19) :
    infinityFactorSample i.val=true := by
  fin_cases i
  · exact infinity_factor_sample_00
  · exact infinity_factor_sample_01
  · exact infinity_factor_sample_02
  · exact infinity_factor_sample_03
  · exact infinity_factor_sample_04
  · exact infinity_factor_sample_05
  · exact infinity_factor_sample_06
  · exact infinity_factor_sample_07
  · exact infinity_factor_sample_08
  · exact infinity_factor_sample_09
  · exact infinity_factor_sample_10
  · exact infinity_factor_sample_11
  · exact infinity_factor_sample_12
  · exact infinity_factor_sample_13
  · exact infinity_factor_sample_14
  · exact infinity_factor_sample_15
  · exact infinity_factor_sample_16
  · exact infinity_factor_sample_17
  · exact infinity_factor_sample_18

def infinityFactorGrid (i : Fin 19) : ZMod 1031 := i.val

theorem infinity_factor_grid_injective : Function.Injective infinityFactorGrid := by
  intro i j h
  have hi : i.val<1031 := i.isLt.trans (by decide)
  have hj : j.val<1031 := j.isLt.trans (by decide)
  have hv:=congrArg ZMod.val h
  change ((i.val:ℕ):ZMod 1031).val=((j.val:ℕ):ZMod 1031).val at hv
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at hv
  exact Fin.ext hv

theorem archive_infinity_factor_mod_1031 :
    archiveInfinityS (0:ZMod 1031) 559=infinityResidueFactor (ZMod 1031) := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ infinity_factor_grid_injective
  · intro i
    rw [archive_infinity_S_zero_eval,infinity_residue_factor_eval]
    exact of_decide_eq_true (infinity_factor_sample_all i)
  · rw [Fintype.card_fin]
    exact max_lt_iff.mpr
      ⟨Nat.lt_succ_of_le (archive_infinity_S_top (0:ZMod 1031) 559).1,
        Nat.lt_succ_of_le (infinity_residue_factor_cap (ZMod 1031)).1⟩

theorem infinity_residue_factor_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) :
    (infinityResidueFactor R).map f=infinityResidueFactor S := by
  have h912 : f (912:R)=(912:S) := by
    change f ((912:ℕ):R)=((912:ℕ):S)
    exact map_natCast f 912
  have h2 : f (2:R)=(2:S) := by
    change f ((2:ℕ):R)=((2:ℕ):S)
    exact map_natCast f 2
  simp [infinityResidueFactor,h912,h2]

theorem archive_infinity_factor_in_extension {R : Type*} [CommRing R]
    (j : ZMod 1031→+*R) :
    archiveInfinityS (0:R) 559=infinityResidueFactor R := by
  have j0 : j (0:ZMod 1031)=0 := map_zero j
  have ju : j (559:ZMod 1031)=(559:R) := by
    change j ((559:ℕ):ZMod 1031)=((559:ℕ):R)
    exact map_natCast j 559
  have h:=congrArg (Polynomial.map j) archive_infinity_factor_mod_1031
  rw [archive_infinity_S_map,j0,ju,infinity_residue_factor_map] at h
  exact h

/-- The three centers are exact statements about one residue,
not assertions that the original opposite opening equals a center. -/
theorem archive_infinity_residue_center {R : Type*} [CommRing R] [IsDomain R]
    (j : ZMod 1031→+*R) (v : R) (root : (archiveInfinityS 0 559).eval v=0) :
    v=0 ∨ v=1 ∨ 2*v=1 := by
  have live : (912:R)≠0 := by
    have a : (912:ZMod 1031)*1005=1 := by decide
    have b : (912:R)*1005=1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg j a
    intro z
    rw [z,zero_mul] at b
    exact zero_ne_one b
  rw [archive_infinity_factor_in_extension j,infinity_residue_factor_eval] at root
  rcases mul_eq_zero.mp root with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left live))
    · exact Or.inr (Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)))
  · exact Or.inr (Or.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
