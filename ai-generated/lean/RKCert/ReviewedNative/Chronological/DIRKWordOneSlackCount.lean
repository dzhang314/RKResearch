module

public import RKCert.ReviewedNative.Chronological.AnchoredOneSlack
public import RKCert.ReviewedNative.Chronological.DIRKWordEarlyCount
public import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.ReviewedNative.ChangeCoefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

public section

/-! # The one-slack DIRK word-rank schedule

Keep both native grade-six credits. Only the large thresholds,
beginning at the fourth layer, change. -/

namespace RKResearch.Certified.Graded.Chronological

open RKResearch Module Reverse
open scoped BigOperators

/-- Later DIRK rank activations after the one-slack exclusion.
The second layer still receives the separate two early credits. -/
@[expose] def dirkOneSlackRankThreshold (k : ℕ) : ℕ :=
  if k=2 then 8 else if 4≤k then 2*k*k+k-2 else wordRankThreshold 0 k

/-- The large-rank activations and the established early credits
are counted on the same two physical flags. -/
@[expose] def dirkOneSlackWordCharge (m j : ℕ) : ℕ :=
  dirkGradeSixScheduledWordCharge dirkOneSlackRankThreshold m j

private theorem dirkOneSlack_initial_shape (m j : ℕ) (hj : j≤7) :
    (∑ k∈Finset.Icc 1 m, (j+1-dirkOneSlackRankThreshold k)) =
      if m=0 then 0 else j-2 := by
  by_cases empty : m=0
  · simp [empty]
  simp only [empty,ite_false]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)]
  · change j+1-3=j-2
    omega
  · intro k hk no
    have pos : 1≤k := (Finset.mem_Icc.mp hk).1
    have ge : 8≤dirkOneSlackRankThreshold k := by
      by_cases second : k=2
      · simp [dirkOneSlackRankThreshold,second]
      · by_cases big : 4≤k
        · simp only [dirkOneSlackRankThreshold,second,ite_false,big,ite_true]
          have mul := Nat.mul_le_mul (show 8≤2*k by omega) big
          omega
        · have eq : k=3 := by omega
          subst k
          decide
    exact Nat.sub_eq_zero_of_le (by omega)

private theorem dirk_one_slack_step
    {K : Type*} [Field K] {s p n k : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b)
    (pos : 0<k) (cut : n+2≤p/2) (act : dirkOneSlackRankThreshold k≤n+2) :
    finrank K (acWordZeroSpace A (n+1))+k≤finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n)+k≤finrank K (primitiveBack A b (n+1)) := by
  by_cases second : k=2
  · subst k
    change 8≤n+2 at act
    have n₆ : 6≤n := by omega
    exact word_rank_double_gain_of_seven_inputs ha ho n₆ (by omega)
  have ordered : ∀ i j : Fin (s+1), i.val<j.val+0 → A i j=0 :=
    fun i j hij => ha hij
  by_cases large : 4≤k
  · simp only [dirkOneSlackRankThreshold,second,ite_false,large,ite_true] at act
    let d := 2*k*k+k-3
    have prod : 0<2*k*k := Nat.mul_pos (Nat.mul_pos (by decide) pos) pos
    have hd : 0<d := by dsimp [d]; omega
    have grade : d≤n+1 := by dsimp [d]; omega
    have rule : ResidualBandRankRule K d k 0 := by
      intro g P tri origin first top
      let j : Fin d := ⟨0,hd⟩
      have same : j.castSucc=(0 : Fin (d+1)) := Fin.ext rfl
      have e := origin _ (P.clockDefect j)
      change ((j.val+1 : ℕ):K)*P.h 0 j.succ-P.x 0*P.h 0 j.castSucc=0 at e
      rw [first j.succ,first j.castSucc,ite_eq_right (Fin.succ_ne_zero j),ite_eq_left same,
        mul_zero,mul_one,zero_sub,neg_eq_zero] at e
      exact P.rank_of_one_slack_width large (by dsimp [d]; omega) e origin
        (fun i ip id => (ho.hasQuadratureOrder.isUnit ip (by omega)).ne_zero)
        top (fun i j h => tri i j (by simpa only [Nat.add_zero] using h))
    exact ho.two_sided_rank_step_of_band_rule (d := d) (e := 0) (by decide) ordered hd rule
      (by omega) (by omega) (Or.inl grade)
  · simp only [dirkOneSlackRankThreshold,second,ite_false,large] at act
    have act' : 2*k*k+k≤n+2 := by simpa [wordRankThreshold] using act
    let d := 2*k*k+k-1
    have prod : 0<2*k*k := Nat.mul_pos (Nat.mul_pos (by decide) pos) pos
    have hd : 0<d := by dsimp [d]; omega
    have width : 2*k*(k-0)+k+0≤d+1 := by simp only [Nat.sub_zero,Nat.add_zero,d]; omega
    exact ho.two_sided_rank_step (d := d) (e := 0) (by decide) ordered hd width
      (by omega) (by omega) (Or.inl (by dsimp [d]; omega))

/-- The one-slack mixed allocation now pays both actual word flags
over a field, with the grade-six credits unchanged. -/
theorem dirk_two_sided_stages_field_with_native_one_slack
    {K : Type*} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 12≤p) (m : ℕ) :
    (p+1)/2+1+dirkOneSlackWordCharge m (p/2)+dirkOneSlackWordCharge m ((p-1)/2)≤s := by
  cases s with
  | zero =>
    have zero := ho.hasQuadratureOrder 0 (by omega : 0<p)
    simp [dotProduct] at zero
  | succ s =>
    obtain ⟨front,rear⟩ := dirk_word_grade_three_to_six_and_seven_gains ha ho hp
    exact ho.dirk_two_sided_stages_field_of_grade_six_schedule ha hp m dirkOneSlackRankThreshold
      (dirkOneSlack_initial_shape m) front rear (fun _ _ => dirk_one_slack_step ha ho)

/-- Passing to a maximal residue field retains the same word-stage
bound over every nonzero commutative coefficient ring. -/
theorem dirk_two_sided_stages_with_native_one_slack
    {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 12≤p) (m : ℕ) :
    (p+1)/2+1+dirkOneSlackWordCharge m (p/2)+dirkOneSlackWordCharge m ((p-1)/2)≤s := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have tri : (A.map f).IsLowerTriangular := by
    intro i j lt
    change f (A i j) = 0
    rw [ha lt,map_zero]
  exact dirk_two_sided_stages_field_with_native_one_slack tri (ho.map f) hp m

/-- The exact two flag charges and their grand total at order 256. -/
theorem dirk_one_slack_word_charge_order256 :
    dirkOneSlackWordCharge 7 128=607 ∧ dirkOneSlackWordCharge 7 127=600 ∧
      129+dirkOneSlackWordCharge 7 128+dirkOneSlackWordCharge 7 127=1336 := by decide

/-- The one-slack DIRK word-only bound at order 256. -/
theorem dirk_word_order256_stages_of_one_slack
    {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder 256 A b) : 1336≤s := by
  have bound := dirk_two_sided_stages_with_native_one_slack ha ho (by decide) 7
  change 129+dirkOneSlackWordCharge 7 128+dirkOneSlackWordCharge 7 127≤s at bound
  rwa [dirk_one_slack_word_charge_order256.2.2] at bound

end RKResearch.Certified.Graded.Chronological
