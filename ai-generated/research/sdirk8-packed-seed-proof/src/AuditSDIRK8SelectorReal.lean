module

public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.PolynomialBracket
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! Two exact point signs for the already selected degree-28 polynomial.
The negative polynomial has the increasing sign pattern used by the
existing real bracket theorem. No uniqueness or method-order assertion. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open IntegerPolyRootReplay
open RKCert.ReviewedNative.PolynomialBracket (horner map_horner exists_real_horner_root)

private def oppositeCoeffs (p : ZP) : List ℚ := p.map fun c => ((-c : Int) : ℚ)

private theorem read_opposite (p : ZP) (x : ℝ) :
    horner ((oppositeCoeffs p).map (Rat.castHom ℝ)) x = -eval p x := by
  induction p with
  | nil =>
    change (0 : ℝ) = -0
    rw [neg_zero]
  | cons a p ih =>
    change (Rat.castHom ℝ) ((-a : Int) : ℚ) +
      x*horner ((oppositeCoeffs p).map (Rat.castHom ℝ)) x = -((a : ℝ)+x*eval p x)
    rw [ih]
    simp only [Rat.coe_castHom, Int.cast_neg, Rat.cast_neg, Rat.cast_intCast]
    ring

private theorem selector_lower_sign :
    horner (oppositeCoeffs P) ((400205 : ℚ)/1000) < 0 := by decide +kernel

private theorem selector_upper_sign :
    0 < horner (oppositeCoeffs P) ((400218 : ℚ)/1000) := by decide +kernel

private theorem cast_horner_real (p : List ℚ) (x : ℚ) :
    ((horner p x : ℚ) : ℝ) = horner (p.map (Rat.castHom ℝ)) (x : ℝ) :=
  map_horner (Rat.castHom ℝ) p x

/-- There is a real selector root in the original bracket. In the generator's
clock scale z=y/13 this is the interval (30.785,30.786). -/
theorem exists_real_selector_root :
    ∃ y ∈ Set.Ioo ((400205 : ℝ)/1000) ((400218 : ℝ)/1000), eval P y = 0 := by
  let cs := oppositeCoeffs P
  have clo : (((400205 : ℚ)/1000 : ℚ) : ℝ) = (400205 : ℝ)/1000 := by norm_num
  have chi : (((400218 : ℚ)/1000 : ℚ) : ℝ) = (400218 : ℝ)/1000 := by norm_num
  have hlo : horner (cs.map (Rat.castHom ℝ)) ((400205 : ℝ)/1000) < 0 := by
    rw [← clo, ← cast_horner_real]
    exact Rat.cast_lt_zero.mpr selector_lower_sign
  have hhi : 0 < horner (cs.map (Rat.castHom ℝ)) ((400218 : ℝ)/1000) := by
    rw [← chi, ← cast_horner_real]
    exact Rat.cast_pos.mpr selector_upper_sign
  obtain ⟨y, hy, hz⟩ := exists_real_horner_root
    (lo := (400205 : ℝ)/1000) (hi := (400218 : ℝ)/1000) (B := 401)
    (by norm_num) (by norm_num) (by norm_num) (cs.map (Rat.castHom ℝ)) hlo hhi
  exact ⟨y, hy, neg_eq_zero.mp ((read_opposite P y).symm.trans hz)⟩

end RKResearch.Certified.SDIRK8ACWordWitness
