module

public import RKCert.ReviewedNative.HalfGradePairPeeling
public import RKCert.ReviewedNative.MixedPrimitiveAdjoint
public import RKCert.ReviewedNative.PolynomialStageSeparation

import Mathlib.Algebra.Polynomial.OfFn
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Common low models from equality of the actual numerical flags -/

namespace RKResearch.Certified.Graded.MixedLow

open RKResearch FiniteRootedTree Polynomial ContextCompletion
open RKResearch.Certified.HalfGradePairPeeling
open scoped Matrix FiniteRootedTree

variable {K : Type*} [Field K] {s p half : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

inductive Advance
  | forward
  | reflected

abbrev Expr := Profile Advance

def stages (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) : Expr → Fin s → K
  | .seed => 1
  | .advance .forward a => mat A (stages A b a)
  | .advance .reflected a => mat (normalizedReflection A b) (stages A b a)
  | .product a c => stages A b a * stages A b c

noncomputable def scalar (K : Type*) [Field K] : Expr → K[X]
  | .seed => 1
  | .advance .forward a => primitive (scalar K a)
  | .advance .reflected a => C (unitMoment (scalar K a)) - primitive (scalar K a)
  | .product a c => scalar K a * scalar K c

/-- The scalar polynomial is in the original coordinate. The actual
normalized word model uses its affine reflection. -/
structure Realized (A : Matrix (Fin s) (Fin s) K) (b x : Fin s → K)
    (P : K[X]) (j : ℕ) : Prop where
  degree : P.natDegree ≤ j
  rooted : x - evalNodes A P ∈ zeroSpace A j
  word : x - evalNodes (normalizedReflection A b) (P.comp (1-X)) ∈
    acWordZeroSpace (normalizedReflection A b) j

/-- Equality is only of the actual numerical submodules, at low grades.
Neither model equality nor equality of any formal presentations is assumed. -/
structure LowFlags (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (p half : ℕ) : Prop where
  order : HasOrder p A b
  live : ∀ i, b i ≠ 0
  aligned : reflectedStageRow A b 0 = 0
  paid : 2*half+1 ≤ p
  same : ∀ j ≤ half, treeSpace A j = acWordSpace (normalizedReflection A b) j

theorem reflect_degree (P : K[X]) : (P.comp (1-X)).natDegree ≤ P.natDegree := by
  have d : (1-X : K[X]).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (show (1 : K[X]).natDegree ≤ 1 by simp)
      (show (X : K[X]).natDegree ≤ 1 by simp)
  exact natDegree_comp_le.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left P.natDegree d)

theorem reflect_twice (P : K[X]) : (P.comp (1-X)).comp (1-X) = P := by
  rw [comp_assoc, show (1-X : K[X]).comp (1-X) = X by simp, comp_X]

/-- A shared actual column has a unique paid scalar model in the original
variable. The field Cauchy separation is the existing provider. -/
theorem same_low_model (ho : HasOrder p A b) (live : ∀ i, b i ≠ 0)
    (aligned : reflectedStageRow A b 0 = 0) {j : ℕ} {x : Fin s → K} {P Q : K[X]}
    (dP : P.natDegree ≤ j) (dQ : Q.natDegree ≤ j)
    (hx : x - evalNodes A P ∈ zeroSpace A j)
    (hy : x - evalNodes (normalizedReflection A b) Q ∈ acWordZeroSpace (normalizedReflection A b) j)
    (paid : 2*j+1 ≤ p) : P = Q.comp (1-X) := by
  let H := P - Q.comp (1-X)
  have dH : H.natDegree ≤ j := by
    simpa only [H, max_self] using natDegree_sub_le_of_le dP ((reflect_degree Q).trans dQ)
  let F : Submodule K (Fin s → K) := ⨅ k : Fin (j+1), (probe A b k.val).ker
  have test (k : Fin (j+1)) : probe A b k.val (evalNodes A H) = 0 := by
    have hk := k.isLt
    have r := reflectedProbe_primitive_of_defect ho k.val 0 (by omega) dP hx
    simp only [reflectedProbe_zero_right, pow_zero, one_mul] at r
    let Xk : K[X] := X^k.val
    have op := rooted_normalized_opposite_polynomial_pair ho live aligned
      (show Xk.natDegree ≤ k.val by simp [Xk]) dQ
      (show evalNodes A Xk - evalNodes A Xk ∈ zeroSpace A k.val by simp) hy (by omega)
    have read : row (diag b x) (evalNodes A Xk) = probe A b k.val x := by
      simp only [Xk, row_apply, dotProduct, diag_apply, evalNodes_apply, eval_pow, eval_X]
      exact Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
    rw [read, mul_comm (Q.comp (1-X)) Xk] at op
    rw [probe_evalNodes ho H k.val (by omega)]
    simp only [H, mul_sub, map_sub, eval_sub]
    exact sub_eq_zero.mpr (r.symm.trans op)
  have hm : evalNodes A H ∈ F := by
    simpa only [F, Submodule.mem_iInf, LinearMap.mem_ker] using test
  rw [evalNodes_eq_coeffEval A H dH] at hm
  have zero := coeff_separated_of_quadrature_probes ho.hasQuadratureOrder paid
    (F:=F) (fun k => iInf_le _ k) _ hm
  apply sub_eq_zero.mp
  change H = 0
  ext n
  rw [coeff_zero]
  by_cases h : n ≤ j
  · exact congrFun zero (⟨n, Nat.lt_succ_of_le h⟩ : Fin (j+1))
  · exact coeff_eq_zero_of_natDegree_lt (dH.trans_lt (Nat.lt_of_not_ge h))

private theorem coeff_polynomial (T : Matrix (Fin s) (Fin s) K) {j : ℕ}
    (w : Fin (j+1) → K) :
    ∃ P : K[X], P.natDegree ≤ j ∧ evalNodes T P = coeffEval T j w := by
  classical
  let P := ofFn (j+1) w
  have d : P.natDegree ≤ j := Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos j) w)
  refine ⟨P, d, ?_⟩
  rw [evalNodes_eq_coeffEval T P d]
  congr 1
  funext k
  exact ofFn_coeff_eq_val_of_lt w k.isLt

private theorem polynomial_of_mem_sup (T : Matrix (Fin s) (Fin s) K) {j : ℕ}
    {F : Submodule K (Fin s → K)} {x : Fin s → K}
    (hx : x ∈ (coeffEval T j).range ⊔ F) :
    ∃ P : K[X], P.natDegree ≤ j ∧ x - evalNodes T P ∈ F := by
  obtain ⟨y, ⟨w, hw⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨P, d, eq⟩ := coeff_polynomial T w
  refine ⟨P, d, ?_⟩
  simpa only [eq, hw, add_sub_cancel_left] using hz

private theorem wordSpace_le_model (ho : HasOrder p A b)
    (T : Matrix (Fin s) (Fin s) K) {j : ℕ} (pay : j+1 ≤ p) :
    acWordSpace T j ≤ (coeffEval T j).range ⊔ acWordZeroSpace T j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, hj, rfl⟩
  have pos := t.order.pos
  let k : Fin (j+1) := ⟨(t.order : ℕ)-1, by omega⟩
  have g : (t.order : ℕ) = k.val+1 := by dsimp [k]; omega
  let F := (coeffEval T j).range ⊔ acWordZeroSpace T j
  have a : normTree T (clockTree k.val) ∈ F :=
    (show (coeffEval T j).range ≤ F from le_sup_left) ⟨_, coeffEval_single T j k⟩
  have d : normTree T t - normTree T (clockTree k.val) ∈ F :=
    (show acWordZeroSpace T j ≤ F from le_sup_right)
      (normTree_sub_clockTree_mem_acWordZeroSpace T ht g hj)
  have m : normTree T t ∈ F := by simpa only [sub_add_cancel] using F.add_mem d a
  exact (F.smul_mem_iff_of_isUnit (forestFactorial_isUnit ho t (hj.trans pay))).mp m

/-- The affine change of numerical clock preserves the polynomial
column image at every grade, regardless of the two primitives. -/
private theorem coeffEval_range_eq_of_reflected_nodes {T : Matrix (Fin s) (Fin s) K}
    (clock : nodes T = 1 - nodes A) (j : ℕ) :
    (coeffEval A j).range = (coeffEval T j).range := by
  have expand (U : Matrix (Fin s) (Fin s) K) (w : Fin (j+1) → K) :
      coeffEval U j w = ∑ k, w k • (nodes U)^k.val := by
    rw [coeffEval_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [normTree_clockTree]
    rfl
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    obtain ⟨v, e⟩ := exists_weighted_clock_reflection (nodes A) (1 : Fin s → K) w
    refine ⟨v, ?_⟩
    simpa only [expand, clock, one_mul] using e
  · rintro _ ⟨w, rfl⟩
    obtain ⟨v, e⟩ := exists_weighted_clock_reflection (nodes T) (1 : Fin s → K) w
    refine ⟨v, ?_⟩
    have flip : 1 - nodes T = nodes A := by rw [clock, sub_sub_cancel]
    simpa only [expand, flip, one_mul] using e

/-- Comparing just the two pure subspaces suffices for comparing their
complete numerical flags: polynomial columns are shared by the actual
complementary clocks. No reflected order is assumed for cancellation. -/
theorem treeSpace_eq_normalizedReflection_acWordSpace_of_zeroSpace_eq
    (ho : HasOrder p A b) (live : ∀ i, b i ≠ 0) (aligned : reflectedStageRow A b 0 = 0)
    {j : ℕ} (pay : j+1 ≤ p)
    (pureAgreement : zeroSpace A j = acWordZeroSpace (normalizedReflection A b) j) :
    treeSpace A j = acWordSpace (normalizedReflection A b) j := by
  rw [treeSpace_coeff_sup ho pay,
    coeffEval_range_eq_of_reflected_nodes (normalizedReflection_nodes A b live aligned) j,
    pureAgreement]
  exact le_antisymm (acWordMidpoint_le_wordSpace _ le_rfl) (wordSpace_le_model ho _ pay)

/-- Low-pure equality is a sufficient input to the field mixed rule
engine. This uses only degrees already paid by the original order. -/
theorem LowFlags.of_pure_agreement (ho : HasOrder p A b) (live : ∀ i, b i ≠ 0)
    (aligned : reflectedStageRow A b 0 = 0) (paid : 2*half+1 ≤ p)
    (samePure : ∀ j ≤ half, zeroSpace A j = acWordZeroSpace (normalizedReflection A b) j) :
    LowFlags A b p half :=
  ⟨ho, live, aligned, paid, fun j hj =>
    treeSpace_eq_normalizedReflection_acWordSpace_of_zeroSpace_eq ho live aligned
      (by omega) (samePure j hj)⟩

private theorem rooted_model_mem {j : ℕ} {x : Fin s → K} {P : K[X]}
    (d : P.natDegree ≤ j) (h : x - evalNodes A P ∈ zeroSpace A j) : x ∈ treeSpace A j := by
  simpa only [sub_add_cancel] using
    (treeSpace A j).add_mem (zeroSpace_le_treeSpace A j h) (evalNodes_mem_treeSpace A P d)

private theorem word_model_mem (T : Matrix (Fin s) (Fin s) K) {j : ℕ}
    {x : Fin s → K} {Q : K[X]} (d : Q.natDegree ≤ j)
    (h : x - evalNodes T Q ∈ acWordZeroSpace T j) : x ∈ acWordSpace T j := by
  apply acWordMidpoint_le_wordSpace T (le_refl j)
  apply Submodule.mem_sup.mpr
  refine ⟨evalNodes T Q, ?_, x - evalNodes T Q, h, by abel⟩
  rw [evalNodes_eq_coeffEval T Q d]
  exact ⟨_, rfl⟩

private theorem from_rooted (G : LowFlags A b p half) {j : ℕ} (low : j ≤ half)
    {x : Fin s → K} {P : K[X]} (d : P.natDegree ≤ j)
    (hx : x - evalNodes A P ∈ zeroSpace A j) : Realized A b x P j := by
  have paid := G.paid
  have mw : x ∈ acWordSpace (normalizedReflection A b) j := G.same j low ▸ rooted_model_mem d hx
  obtain ⟨Q, dQ, hy⟩ := polynomial_of_mem_sup _ (wordSpace_le_model G.order _ (by omega) mw)
  have agree := same_low_model G.order G.live G.aligned d dQ hx hy (by omega)
  refine ⟨d, hx, ?_⟩
  simpa only [agree, reflect_twice] using hy

private theorem from_word (G : LowFlags A b p half) {j : ℕ} (low : j ≤ half)
    {x : Fin s → K} {Q : K[X]} (d : Q.natDegree ≤ j)
    (hy : x - evalNodes (normalizedReflection A b) Q ∈ acWordZeroSpace (normalizedReflection A b) j) :
    Realized A b x (Q.comp (1-X)) j := by
  have paid := G.paid
  have mr : x ∈ treeSpace A j := (G.same j low).symm ▸ word_model_mem _ d hy
  rw [treeSpace_coeff_sup G.order (q:=j) (by omega)] at mr
  obtain ⟨P, dP, hx⟩ := polynomial_of_mem_sup _ mr
  have agree := same_low_model G.order G.live G.aligned dP d hx hy (by omega)
  refine ⟨(reflect_degree Q).trans d, agree ▸ hx, ?_⟩
  simpa only [reflect_twice] using hy

private theorem word_advance (ho : HasOrder p A b) (T : Matrix (Fin s) (Fin s) K) {j : ℕ}
    {x : Fin s → K} {Q : K[X]} (d : Q.natDegree ≤ j)
    (hy : x - evalNodes T Q ∈ acWordZeroSpace T j) (pay : j+1 ≤ p) :
    mat T x - evalNodes T (primitive Q) ∈ acWordZeroSpace T (j+1) := by
  have step := mat_acWordZeroSpace_of_unit T j
    (fun t ht => ho.natCast_isUnit t.order.pos (ht.trans pay)) hy
  change mat T (x - evalNodes T Q) ∈ acWordZeroSpace T (j+1) at step
  rw [map_sub] at step
  have credit := primitive_residual_mem_of_monomials T Q d
    (fun n _ => (ho.natCast_isUnit (n:=n+1) (by omega) (by omega)).ne_zero)
    (fun n hn => acWordZeroSpace_mono T (Nat.succ_le_succ hn)
      (monomialStageDefect_mem_acWordZeroSpace T n))
  rw [← show (mat T x - mat T (evalNodes T Q)) +
      (mat T (evalNodes T Q) - evalNodes T (primitive Q)) =
      mat T x - evalNodes T (primitive Q) by abel]
  exact (acWordZeroSpace T (j+1)).add_mem step credit

/-- Every low mixed expression has both actual models, inferred from raw
span equality and the paid uniqueness check. No higher grade is used. -/
theorem realize (G : LowFlags A b p half) (a : Expr) (low : a.grade ≤ half) :
    Realized A b (stages A b a) (scalar K a) a.grade := by
  have paid := G.paid
  induction a with
  | seed =>
    have ev (T : Matrix (Fin s) (Fin s) K) : evalNodes T (1 : K[X]) = 1 := by ext i; simp
    exact ⟨by simp [scalar, Profile.grade], by simp [stages, scalar, ev],
      by simp [stages, scalar, ev]⟩
  | advance o a ih =>
    simp only [Profile.grade] at low
    have h := ih (by omega)
    cases o with
    | forward =>
      exact from_rooted G low (primitive_natDegree_le h.degree)
        (rooted_polynomial_model_advance G.order h.degree h.rooted (by omega))
    | reflected =>
      have d := (reflect_degree (scalar K a)).trans h.degree
      have r := from_word G low (primitive_natDegree_le d)
        (word_advance G.order _ d h.word (by omega))
      have f : (primitive ((scalar K a).comp (1-X))).comp (1-X) = scalar K (.advance .reflected a) := by
        rw [primitive_comp_one_sub (PaidUnits.of_tableau G.order) _ (by omega), reflect_twice]
        rfl
      rw [f] at r
      exact r
  | product a c ihA ihC =>
    simp only [Profile.grade] at low
    have ha := ihA (by omega)
    have hc := ihC (by omega)
    exact from_rooted G low (natDegree_mul_le_of_le ha.degree hc.degree)
      (rooted_polynomial_model_mul G.order ha.degree hc.degree ha.rooted hc.rooted (by omega))

end RKResearch.Certified.Graded.MixedLow
