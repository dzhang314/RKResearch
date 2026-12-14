module

public import AuditSDIRK8DefectCubic
public import AuditSDIRK8ActualNodalWeight
import Lean.Elab.Tactic.Omega

public section

/-! The literal output weight times the literal stage defect loads the
same cubic divided by the nodal derivative at each physical stage. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (allFactors clocks factorHeads headIndex vecAt z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

private theorem signed_weight_slot {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 10) :
    let l := qEval (vecAt factorHeads.2 (headIndex i.val)) y
    let r := qEval (vecAt runningRecips (5+headIndex i.val)) y
    (if i.val < 5 then l else -l) * (if i.val < 5 then r else -r) = 1 := by
  let j : Fin 5 := ⟨headIndex i.val, headIndex_lt_five i⟩
  let k : Fin 12 := ⟨5+j.val, by have h := j.isLt; omega⟩
  let l := qEval (vecAt factorHeads.2 j.val) y
  let r := qEval (vecAt runningRecips (5+j.val)) y
  have h := LegacyInverse.eval_constructor_slot_mul root k
  change r * qEval ((allFactors factorHeads.1 factorHeads.2).getD (5+j.val) []) y = 1 at h
  rw [LegacyInverse.constructor_factor_L j] at h
  have h1 : l*r = 1 := (mul_comm l r).trans h
  change (if i.val < 5 then l else -l) * (if i.val < 5 then r else -r) = 1
  by_cases hi : i.val < 5
  · simpa only [ite_eq_left hi] using h1
  · simpa only [ite_eq_right hi, neg_mul_neg] using h1

private theorem eval_weight_signed_factor {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 10) :
    let x (j : Fin 10) := qEval (vecAt clocks j.val) y
    let l := qEval (vecAt factorHeads.2 (headIndex i.val)) y
    qEval (rawWeightOf tableau i) y =
      (if i.val < 5 then l else -l) * Lagrange.nodalWeight Finset.univ x i := by
  let j : Fin 5 := ⟨headIndex i.val, headIndex_lt_five i⟩
  let k : Fin 10 := ⟨j.val, j.isLt.trans (by decide)⟩
  let x (a : Fin 10) := qEval (vecAt clocks a.val) y
  let v := qEval z y
  let R (a : Fin 10) := normalizedClockMoment v (Lagrange.nodal (Finset.univ.erase a) x) +
    (affineWeightPatch v (qEval lambdaSeed y)).eval (x a)
  let l := qEval (vecAt factorHeads.2 j.val) y
  have hp := eval_legacy_L_nodal_pair root j
  have hL : (if i.val < 5 then l else -l) = R i := by
    by_cases hi : i.val < 5
    · have hk : k = i := by
        apply Fin.ext
        change headIndex i.val = i.val
        rw [headIndex, ite_eq_left hi]
      rw [ite_eq_left hi]
      exact hp.1.trans (congrArg R hk)
    · have hk : k.rev = i := by
        apply Fin.ext
        rw [Fin.val_rev]
        change 10-(headIndex i.val+1) = i.val
        rw [headIndex, ite_eq_right hi]
        have h := i.isLt
        omega
      rw [ite_eq_right hi]
      exact hp.2.trans (congrArg R hk)
  have hb := eval_selected_nodal_weight_read root i
  change qEval (rawWeightOf tableau i) y = R i * Lagrange.nodalWeight Finset.univ x i at hb
  rw [← hL] at hb
  exact hb

private theorem cancel_signed_factor {K : Type*} [CommMonoid K]
    (l r p w : K) (h : l*r = 1) : (l*w)*(p*r) = p*w := by
  calc
    _ = (l*r)*(p*w) := by ac_rfl
    _ = _ := by rw [h, one_mul]

/-- All ten actual values b_i g_i are the same cubic sampled in nodal
denominator coordinates. The four opening slots are interpolation, not
applications of the later-slot reciprocal formula. -/
theorem eval_selected_nodal_defect_read {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    let x (i : Fin 10) := qEval (vecAt clocks i.val) y
    ∀ i : Fin 10, qEval (rawWeightOf tableau i) y * qEval (vecAt selectedDefect i.val) y =
      (selectedDefectNumerator y).eval (x i) * Lagrange.nodalWeight Finset.univ x i := by
  dsimp only
  intro i
  have hb := eval_weight_signed_factor root i
  by_cases hi : i.val < 4
  · dsimp only at hb
    have h5 : i.val < 5 := hi.trans (by decide)
    have hind : headIndex i.val = i.val := by rw [headIndex, ite_eq_left h5]
    simp only [ite_eq_left h5, hind] at hb
    have hp := eval_defectNumerator_opening root (⟨i.val,hi⟩ : Fin 4)
    change (selectedDefectNumerator y).eval (qEval (vecAt clocks i.val) y) =
      qEval (vecAt selectedDefect i.val) y * qEval (vecAt factorHeads.2 i.val) y at hp
    rw [hb, hp]
    ac_rfl
  · rw [hb, eval_defect_later root i hi]
    exact cancel_signed_factor _ _ _ _ (signed_weight_slot root i)

/-- The one-defect moments vanish through degree five for the actual tableau. -/
theorem eval_selected_one_defect_moments {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    ∀ j : ℕ, j ≤ 5 →
      (∑ i : Fin 10, qEval (rawWeightOf tableau i) y * qEval (vecAt selectedDefect i.val) y *
        qEval (vecAt clocks i.val) y ^ j) = 0 :=
  (eval_selected_moments_of_nodal_reads y (selectedDefectNumerator y) (selectedDefectNumerator_degree y)
    (eval_selected_clock_injective root) (eval_selected_nodal_weight_read root)
    (eval_selected_nodal_defect_read root)).2

end RKResearch.Certified.SDIRK8ACWordWitness
