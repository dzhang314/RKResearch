module

public import RKCert.ReviewedNative.MixedPaidPairing

import RKCert.ReviewedNative.TreeOrderEquiv
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The reflected ordinary tableau from the actual mixed pairing -/

namespace RKResearch.Certified.Graded.MixedLow

open RKResearch FiniteRootedTree Polynomial ContextCompletion RKResearch.FiniteSeries
open RKResearch.Certified.HalfGradePairPeeling
open scoped Matrix FiniteRootedTree

variable {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- Ordinary rooted stage syntax uses only the reflected primitive. -/
def reflectedTree : FiniteRootedTree → Expr
  | .leaf => .seed
  | .butcherProduct t u => .product (reflectedTree t) (.advance .reflected (reflectedTree u))

theorem reflectedTree_grade_succ (t : FiniteRootedTree) :
    (reflectedTree t).grade+1 = (t.order : ℕ) := by
  induction t with
  | leaf => simp [reflectedTree, Profile.grade, order]
  | butcherProduct t u ht hu =>
    simp only [reflectedTree, Profile.grade, order, PNat.add_coe]
    omega

theorem reflectedTree_stages (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K)
    (t : FiniteRootedTree) :
    stages A b (reflectedTree t) = Φ t (normalizedReflection A b) := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    simp only [reflectedTree, stages, Φ, ht, hu, mat_apply]

private noncomputable def identityMoment (K : Type*) [Field K] (p : ℕ) :
    MomentProjection K (K[X]) p where
  project := AlgHom.id K (K[X])
  normal := LinearMap.id
  retract _ := rfl
  reduce_degree _ := le_rfl
  paid_reduction _ _ := rfl

private theorem identityColumn_degree_paid {t : FiniteRootedTree}
    (h : scalar K (reflectedTree t) = ((identityMoment K p).model.column t).comp (1-X))
    (pay : (t.order : ℕ) ≤ p) : ((identityMoment K p).model.column t).natDegree+1 ≤ p := by
  have e : (scalar K (reflectedTree t)).comp (1-X) = (identityMoment K p).model.column t := by
    rw [h, reflect_twice]
  have d := (reflect_degree (scalar K (reflectedTree t))).trans (scalar_natDegree_le (K:=K) (reflectedTree t))
  rw [e] at d
  exact (Nat.succ_le_succ d).trans ((reflectedTree_grade_succ t).le.trans pay)

/-- The common-forward scalar model is the existing ordinary polynomial
model, in the reflected variable. -/
private theorem reflectedTree_scalar (units : PaidUnits K p) (t : FiniteRootedTree)
    (pay : (t.order : ℕ) ≤ p) :
    scalar K (reflectedTree t) = ((identityMoment K p).model.column t).comp (1-X) := by
  induction t with
  | leaf => simp [reflectedTree, scalar]
  | butcherProduct t u iht ihu =>
    simp only [order, PNat.add_coe] at pay
    have ht := iht (by omega)
    have hu := ihu (by omega)
    let Q := (identityMoment K p).model.column u
    have d : Q.natDegree+1 ≤ p := identityColumn_degree_paid hu (by omega)
    change scalar K (reflectedTree t) *
      (C (unitMoment (scalar K (reflectedTree u))) - primitive (scalar K (reflectedTree u))) =
        (((identityMoment K p).model.column t) * primitive Q).comp (1-X)
    rw [ht, hu, mul_comp, primitive_comp_one_sub units Q d]

private theorem unitMoment_reflect (units : PaidUnits K p) (f : K[X])
    (pay : f.natDegree+1 ≤ p) : unitMoment (f.comp (1-X)) = unitMoment f := by
  have e := congrArg (eval (0 : K)) (primitive_comp_one_sub units f pay)
  simp only [eval_comp, eval_sub, eval_one, eval_X, sub_zero, eval_C,
    ← coeff_zero_eq_eval_zero, primitive_coeff_zero] at e
  exact e.symm

/-- Conditional ordinary reflection over the field: the raw numerical
flags need to agree only through half grade. -/
theorem normalizedReflection_hasOrder (G : LowFlags A b p ((p-1)/2)) :
    HasOrder p (normalizedReflection A b) b := by
  intro t pay
  have units := PaidUnits.of_tableau G.order
  have scalarEq := reflectedTree_scalar units t pay
  have read := mixed_output G (reflectedTree t) ((reflectedTree_grade_succ t).le.trans pay)
  rw [reflectedTree_stages, scalarEq,
    unitMoment_reflect units _ (identityColumn_degree_paid scalarEq pay)] at read
  change ((t.factorial : ℕ) : K) * row b (Φ t (normalizedReflection A b)) = 1
  rw [read]
  exact (identityMoment K p).hasOrder units t pay

/-- After the actual reversal of stage indices a lower triangular source
gives an ordinary lower triangular reflected tableau of the same order. -/
theorem reversed_normalizedReflection_dirk (G : LowFlags A b p ((p-1)/2))
    (tri : A.IsLowerTriangular) :
    ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular ∧
      HasOrder p ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.revPerm) := by
  refine ⟨?_, (RKResearch.Certified.TreeOrderEquiv.order_iff Fin.revPerm
    (normalizedReflection A b) b p).mpr (normalizedReflection_hasOrder G)⟩
  intro i j hij
  change i < j at hij
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hzero : A j.rev i.rev = 0 := tri (i:=j.rev) (j:=i.rev) hrev
  change (b i.rev)⁻¹ * (A j.rev i.rev * b j.rev) = 0
  rw [hzero, zero_mul, mul_zero]

end RKResearch.Certified.Graded.MixedLow
