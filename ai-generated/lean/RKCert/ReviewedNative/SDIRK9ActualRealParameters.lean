module

public import RKCert.ReviewedNative.SDIRK9ActualRealData
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two concrete real generators and simultaneous splitting of each of the
five actual witness clock quadratics, on the very same pair of generators. -/
namespace RKResearch.Certified.SDIRK9ActualReal

open DirectedRatBox

noncomputable def realValue (a : Coeff) (q z : ℝ) : ℝ :=
  horner (a.map fun r => ratHorner r q) z

theorem value_enclosed {q z : ℝ} (hq : Encloses qBox q) (hz : Encloses zBox z) (a : Coeff) :
    Encloses (boxValue a) (realValue a q z) :=
  horner_sound (map_sound (fun r => rat_horner_sound r hq) a) hz

theorem actual_discriminant {q z : ℝ} (hq : Encloses qBox q) (hz : Encloses zBox z)
    (i : PairIndex) :
    0 < realValue (pairSum i) q z * realValue (pairSum i) q z - 4 * realValue (pairProd i) q z := by
  have hs := value_enclosed hq hz (pairSum i)
  have hp := value_enclosed hq hz (pairProd i)
  apply positive (U := discBox i) _ (discriminants_pos i)
  exact enclose_sub (enclose_mul hs hs) (enclose_mul (by simpa using (enclose_point (K:=ℝ) 4)) hp)

private theorem horner_continuous (L : List ℝ) : Continuous (horner L) := by
  induction L with
  | nil => exact continuous_const
  | cons a L ih => exact continuous_const.add (continuous_id.mul ih)

private theorem exists_root (L : List ℚ) (U : Box) (hu : U.lo ≤ U.hi)
    (ends : 0 < (ratHornerBox L (point U.lo)).lo ∧ (ratHornerBox L (point U.hi)).hi < 0) :
    ∃ x : ℝ, Encloses U x ∧ ratHorner L x = 0 := by
  have lo := positive (rat_horner_sound (K := ℝ) L (enclose_point U.lo)) ends.1
  have hi := negative (rat_horner_sound (K := ℝ) L (enclose_point U.hi)) ends.2
  apply intermediate_value_Icc' (Rat.cast_le.mpr hu) (horner_continuous _).continuousOn
  exact ⟨hi.le,lo.le⟩

theorem two_real_roots (s p : ℝ) (h : 0<s*s-4*p) :
    ∃ u v : ℝ, u<v ∧ u+v=s ∧ u*v=p := by
  have pos := Real.sqrt_pos.2 h
  have sq := Real.sq_sqrt h.le
  refine ⟨(s-Real.sqrt (s*s-4*p))/2,(s+Real.sqrt (s*s-4*p))/2,?_,?_,?_⟩
  · linarith
  · ring
  · nlinarith

/-- The generators are simultaneous, and all five products and sums are
the archived ones. Distinctness is asserted within each physical pair. -/
theorem exists_actual_real_split :
    ∃ q z : ℝ, Encloses qBox q ∧ Encloses zBox z ∧
      ratHorner diagonalPoly q = 0 ∧ ratHorner cubicPoly z = 0 ∧
      0 < (7*q+2)⁻¹ ∧
      ∀ i : PairIndex, ∃ u v : ℝ, u<v ∧
        u+v=realValue (pairSum i) q z ∧ u*v=realValue (pairProd i) q z := by
  obtain ⟨q,hq,dq⟩ := exists_root diagonalPoly qBox (by decide +kernel) q_ends
  obtain ⟨z,hz,cz⟩ := exists_root cubicPoly zBox (by decide +kernel) z_ends
  have qp : 0 < q := positive hq (by decide +kernel)
  refine ⟨q,z,hq,hz,dq,cz,inv_pos.mpr (by linarith),?_⟩
  exact fun i => two_real_roots _ _ (actual_discriminant hq hz i)

end RKResearch.Certified.SDIRK9ActualReal
