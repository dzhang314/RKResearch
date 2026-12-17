module

public import RKCert.ReviewedNative.MixedLowModels

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Assemble actual mixed pairings from the common low models

All scalar models use the original forward clock variable. The only
numerical flag equality is the already supplied low one. -/

namespace RKResearch.Certified.Graded.MixedLow

open RKResearch Polynomial ContextCompletion
open RKResearch.Certified.HalfGradePairPeeling
open scoped Matrix

variable {K : Type*} [Field K] {s p half : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

def Advance.adjoint : Advance → Advance
  | .forward => .reflected
  | .reflected => .forward

/-- The degree bound also holds for profiles above the common low band. -/
theorem scalar_natDegree_le (a : Expr) : (scalar K a).natDegree ≤ a.grade := by
  induction a with
  | seed => simp [scalar, Profile.grade]
  | advance o a ih =>
    cases o with
    | forward => exact primitive_natDegree_le ih
    | reflected =>
      change (C (unitMoment (scalar K a)) - primitive (scalar K a)).natDegree ≤ a.grade+1
      simpa only [max_self] using
        natDegree_sub_le_of_le
          (show (C (unitMoment (scalar K a))).natDegree ≤ a.grade+1 by simp)
          (primitive_natDegree_le ih)
  | product a c ha hc => exact natDegree_mul_le_of_le ha hc

/-- The single pairing equation in the common forward variable. -/
def Paired (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (a c : Expr) : Prop :=
  row (diag b (stages A b c)) (stages A b a) = unitMoment (scalar K a * scalar K c)

/-- All local peeling rules come from the actual model and weighted
identities. The high side of a terminal need not have a low model. -/
theorem concrete_rules (G : LowFlags A b p half) {budget : ℕ} (pay : budget+1 ≤ p) :
    Rules Advance.adjoint (Paired A b) half budget := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c h
    unfold Paired at *
    rw [row_weight_pair_comm b (stages A b a) (stages A b c),
      mul_comm (scalar K c) (scalar K a)]
    exact h
  · intro a c ha hc paid
    have ra := realize G a ha
    have rc := realize G c hc
    have h := rooted_normalized_opposite_polynomial_pair G.order G.live G.aligned
      ra.degree ((reflect_degree _).trans rc.degree) ra.rooted rc.word (by omega)
    rw [reflect_twice, mul_comm (scalar K c) (scalar K a)] at h
    exact h
  · intro o a c ha hc paid
    have ra := realize G a ha
    have rc := realize G c hc
    simp only [Profile.grade] at paid
    cases o with
    | forward =>
      have h := rooted_normalized_opposite_polynomial_forward_advance_pair G.order G.live
        G.aligned ra.degree ((reflect_degree _).trans rc.degree) ra.rooted rc.word (by omega)
      rw [reflect_twice, mul_comm (scalar K c) (primitive (scalar K a))] at h
      exact h
    | reflected =>
      have h := rooted_normalized_opposite_polynomial_right_terminal G.order G.live
        G.aligned rc.degree ((reflect_degree _).trans ra.degree) rc.rooted ra.word (by omega)
      rw [reflect_twice,
        row_weight_pair_comm b (mat (normalizedReflection A b) (stages A b a)) (stages A b c),
        mul_comm (scalar K c) (C (unitMoment (scalar K a)) - primitive (scalar K a))] at h
      exact h
  · intro a c d ha hc hd paid
    have ra := realize G a ha
    have rc := realize G c hc
    have rd := realize G d hd
    simp only [Profile.grade] at paid
    have h := rooted_normalized_opposite_polynomial_product_pair G.order G.live G.aligned
      ra.degree rc.degree ((reflect_degree _).trans rd.degree) ra.rooted rc.rooted rd.word (by omega)
    rw [reflect_twice] at h
    exact h
  · intro o a c paid h
    simp only [Profile.grade] at paid
    have da := scalar_natDegree_le (K:=K) a
    have dc := scalar_natDegree_le (K:=K) c
    have units := PaidUnits.of_tableau G.order
    cases o with
    | forward =>
      exact (weighted_polynomial_pair_move_forward_primitive A b G.live units
        (stages A b a) (stages A b c) (scalar K a) (scalar K c) (by omega)).mpr h
    | reflected =>
      exact (weighted_polynomial_pair_move_reflected_primitive A b G.live units
        (stages A b a) (stages A b c) (scalar K a) (scalar K c) (by omega)).mpr h
  · intro a c d _ h
    exact (weighted_polynomial_pair_product_assoc b (stages A b a) (stages A b c) (stages A b d)
      (scalar K a) (scalar K c) (scalar K d)).mpr h
  · intro a c d _ h
    have e := (weighted_polynomial_pair_product_assoc b (stages A b c) (stages A b a) (stages A b d)
      (scalar K c) (scalar K a) (scalar K d)).mpr (show Paired A b c (.product a d) from h)
    change row (diag b (stages A b d)) (stages A b a * stages A b c) =
      (primitive ((scalar K a * scalar K c) * scalar K d)).eval 1
    simpa only [mul_comm (stages A b c) (stages A b a),
      mul_comm (scalar K c) (scalar K a)] using e

/-- The unique-large induction pays the whole mixed pairing from equality
only through the half grade. -/
theorem all_paid (G : LowFlags A b p ((p-1)/2)) (a c : Expr)
    (pay : a.grade+c.grade+1 ≤ p) : Paired A b a c := by
  exact (concrete_rules G (budget:=p-1) (by omega)).all_paid
    (by omega) a c (by omega)

/-- In particular each paid mixed expression has its prescribed output. -/
theorem mixed_output (G : LowFlags A b p ((p-1)/2)) (a : Expr)
    (pay : a.grade+1 ≤ p) : row b (stages A b a) = unitMoment (scalar K a) := by
  have h := all_paid G a .seed (by simpa only [Profile.grade, Nat.add_zero] using pay)
  have one : diag b (1 : Fin s → K) = b := by funext i; simp
  change row (diag b (1 : Fin s → K)) (stages A b a) = unitMoment (scalar K a * 1) at h
  simpa only [one, mul_one] using h

end RKResearch.Certified.Graded.MixedLow
