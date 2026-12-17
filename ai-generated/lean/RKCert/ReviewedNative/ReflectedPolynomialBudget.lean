module
public import RKCert.ReviewedNative.ReflectedMoments
public import RKCert.ReviewedNative.GradedPrimitives
public import RKCert.ReviewedNative.ACWordComplementaryMoments

import RKCert.ReviewedNative.GradedProducts
import Mathlib.Algebra.Polynomial.OfFn

@[expose] public section

/-! # Reflected polynomial probes of the actual reviewed order

The normalized word bridge uses the genuine weight conjugacy. It never
assumes ordinary order for the reflected tableau. -/
namespace RKResearch.Certified.Graded
open RKResearch FiniteRootedTree Polynomial
open scoped Matrix FiniteRootedTree

variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {b : ι → K} {p j : ℕ}

theorem reflectedProbe_zeroSpace (ho : HasOrder p A b) (r k : ℕ)
    {v : ι → K} (hv : v ∈ zeroSpace A j) (pay : r+k+j+1 ≤ p) :
    reflectedProbe A b r k v=0 := by
  induction k generalizing r with
  | zero =>
    rw [reflectedProbe_zero_right]
    exact probe_zeroSpace ho (by omega) hv
  | succ k ih =>
    rw [reflectedProbe_succ_right,ih r (by omega),ih (r+1) (by omega),sub_self]

theorem reflectedProbe_evalNodes (ho : HasOrder p A b) (P : K[X]) (r k : ℕ)
    (pay : r+k+P.natDegree+1 ≤ p) :
    reflectedProbe A b r k (evalNodes A P) =
      (primitive (X^r*((1-X)^k*P))).eval 1 := by
  let H : K[X] := (1-X)^k
  have leOne : (1-X : K[X]).natDegree≤1 :=
    natDegree_sub_le_of_le (show (1:K[X]).natDegree≤1 by simp)
      (show (X:K[X]).natDegree≤1 by simp)
  have hdeg : H.natDegree≤k := by
    simpa only [H,Nat.mul_one] using natDegree_pow_le_of_le k leOne
  have dP : (H*P).natDegree≤k+P.natDegree := natDegree_mul_le_of_le hdeg le_rfl
  have eq : reflectedProbe A b r k (evalNodes A P)=probe A b r (evalNodes A (H*P)) := by
    simp only [reflectedProbe,probe,row_apply,dotProduct,evalNodes_apply,reflectedClock,
      Pi.sub_apply,Pi.one_apply,H,eval_mul,eval_pow,eval_sub,eval_one,eval_X]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq,probe_evalNodes ho (H*P) r (by omega)]

/-- The forward defect pairs to zero at the whole reflected degree budget. -/
theorem reflectedProbe_primitive_of_defect (ho : HasOrder p A b) (r k : ℕ)
    (pay : r+k+j+1 ≤ p) {P : K[X]} (dP : P.natDegree ≤ j) {f : ι → K}
    (hf : f-evalNodes A P ∈ zeroSpace A j) :
    reflectedProbe A b r k f = (primitive (X^r*((1-X)^k*P))).eval 1 := by
  have h := reflectedProbe_zeroSpace ho r k hf pay
  rw [map_sub,sub_eq_zero] at h
  exact h.trans (reflectedProbe_evalNodes ho P r k (by omega))

/-- Exact reflected bush moments, with no sign assumptions on b or the nodes. -/
theorem reflected_power_mass (ho : HasOrder p A b) (k : ℕ) (pay : k+1 ≤ p) :
    ((k+1:ℕ):K) * reflectedProbe A b 0 k 1 = 1 := by
  induction k with
  | zero =>
    have h := probe_normTree ho .leaf 0 (by simpa using pay)
    simpa [order] using h
  | succ k ih =>
    have low := ih (by omega)
    have sh := reflectedProbe_norm_shift ho .leaf 0 k (by simp [order]; omega)
    have eq := reflectedProbe_succ_right A b 0 k 1
    simp only [order,PNat.one_coe,Nat.add_zero,Nat.zero_add,Nat.cast_one,one_mul,normTree_leaf] at sh
    simp only [Nat.cast_add,Nat.cast_one] at low sh ⊢
    linear_combination low - sh + ((k:K)+1)*eq

private theorem mem_rooted_polynomial_model {R : Type*} [CommRing R]
    {T : Matrix ι ι R} {h : ℕ} {P : R[X]} (dP : P.natDegree ≤ h)
    {x : ι → R} (hx : x - evalNodes T P ∈ zeroSpace T h) : x ∈ treeSpace T h := by
  have dz := zeroSpace_le_treeSpace T h hx
  simpa only [sub_add_cancel] using
    (treeSpace T h).add_mem dz (evalNodes_mem_treeSpace T P dP)

private theorem rooted_opposite_word_expand {s h ℓ : ℕ}
    {M : Matrix (Fin s) (Fin s) K} {wgt x y : Fin s → K}
    (ho : HasOrder p M wgt) (hx : x ∈ treeSpace M h) (w : Fin (ℓ+1) → K)
    (hy : y - (∑ j, w j • reflectedStageWeight M wgt j.val) ∈ reverseWordDefect M wgt ℓ)
    (pay : h+ℓ+1 ≤ p) :
    row y x = ∑ j, w j * row (reflectedStageWeight M wgt j.val) x := by
  have ann : reverseWordDefect M wgt ℓ ≤ Reverse.annih (treeSpace M h) := by
    cases ℓ with
    | zero => exact bot_le
    | succ n => exact Reverse.primitiveBack_annih ho h n (by omega)
  have z := Reverse.mem_annih.mp (ann hy) x hx
  rw [row_apply, sub_dotProduct, sub_eq_zero] at z
  refine z.trans ?_
  rw [dotProduct_comm, ← row_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, row_apply, dotProduct_comm, ← row_apply]

private theorem reflectedStageWeight_row {s : ℕ} (M : Matrix (Fin s) (Fin s) K)
    (wgt : Fin s → K) (k : ℕ) (x : Fin s → K) :
    row (reflectedStageWeight M wgt k) x = reflectedProbe M wgt 0 k x := by
  simp only [reflectedStageWeight, reflectedProbe, row_apply, dotProduct, pow_zero, mul_one]

/-- Apply one original primitive to an actual rooted polynomial model.
The divisor and rooted-defect advance both cost only the source grade plus one. -/
theorem rooted_polynomial_model_advance (ho : HasOrder p A b) {h : ℕ}
    {P : K[X]} (dP : P.natDegree ≤ h) {x : ι → K}
    (hx : x - evalNodes A P ∈ zeroSpace A h) (pay : h+1 ≤ p) :
    mat A x - evalNodes A (primitive P) ∈ zeroSpace A (h+1) := by
  have step := mat_zeroSpace ho h pay hx
  change mat A (x - evalNodes A P) ∈ zeroSpace A (h+1) at step
  rw [map_sub] at step
  have d := primitive_defect_of_paid_order ho P dP pay
  rw [← show (mat A x - mat A (evalNodes A P)) +
      (mat A (evalNodes A P) - evalNodes A (primitive P)) =
      mat A x - evalNodes A (primitive P) by abel]
  exact (zeroSpace A (h+1)).add_mem step d

/-- Terminal pairing for an actual original rooted model and an actual
unnormalized reflected word model. The latter's column already carries
the weight diagonal. No reflected ordinary order is assumed. -/
theorem rooted_opposite_word_pair {s h ℓ : ℕ}
    {M : Matrix (Fin s) (Fin s) K} {wgt x y : Fin s → K}
    (ho : HasOrder p M wgt) {P : K[X]} (dP : P.natDegree ≤ h)
    (hx : x - evalNodes M P ∈ zeroSpace M h) (w : Fin (ℓ+1) → K)
    (hy : y - (∑ j, w j • reflectedStageWeight M wgt j.val) ∈ reverseWordDefect M wgt ℓ)
    (pay : h+ℓ+1 ≤ p) :
    row y x = ∑ j, w j * (primitive ((1-X)^j.val * P)).eval 1 := by
  rw [rooted_opposite_word_expand ho (mem_rooted_polynomial_model dP hx) w hy pay]
  apply Finset.sum_congr rfl
  intro j _
  have cost : 0+j.val+h+1 ≤ p := by have := j.isLt; omega
  rw [reflectedStageWeight_row, reflectedProbe_primitive_of_defect ho 0 j.val cost dP hx,
    pow_zero, one_mul]

/-- Multiplying two genuine rooted models adds their grades. The
forest-factorial cancellations belong to the original paid order. -/
theorem rooted_polynomial_model_mul {R : Type*} [CommRing R]
    {T : Matrix ι ι R} {v : ι → R} (ho : HasOrder p T v) {h k : ℕ}
    {P Q : R[X]} (dP : P.natDegree ≤ h) (dQ : Q.natDegree ≤ k)
    {x y : ι → R} (hx : x - evalNodes T P ∈ zeroSpace T h)
    (hy : y - evalNodes T Q ∈ zeroSpace T k) (pay : max h k+1 ≤ p) :
    x*y - evalNodes T (P*Q) ∈ zeroSpace T (h+k) := by
  have left := zeroSpace_mul_treeSpace ho (by omega : k+1 ≤ p) hx
    (mem_rooted_polynomial_model dQ hy)
  have right := zeroSpace_mul_treeSpace ho (by omega : h+1 ≤ p) hy
    (evalNodes_mem_treeSpace T P dP)
  have eval : evalNodes T (P*Q) = evalNodes T P * evalNodes T Q := by
    funext i
    simp
  rw [eval, ← show (x - evalNodes T P)*y + (y - evalNodes T Q)*evalNodes T P =
      x*y - evalNodes T P * evalNodes T Q by ring]
  exact (zeroSpace T (h+k)).add_mem left (Nat.add_comm k h ▸ right)

/-- Reassociate actual weighted products, independently of order or
any model identification. -/
theorem row_weight_product_assoc {R : Type*} [CommSemiring R] (b x y z : ι → R) :
    row (diag b z) (x*y) = row (diag b (y*z)) x := by
  simp only [row_apply, dotProduct, diag_apply, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Moving one product factor to the test preserves the model-pair
equation. Interchange the two factors for the other orientation. -/
theorem weighted_polynomial_pair_product_assoc (b x y z : ι → K) (P Q R : K[X]) :
    (row (diag b z) (x*y) = (primitive ((P*Q)*R)).eval 1) ↔
      (row (diag b (y*z)) x = (primitive (P*(Q*R))).eval 1) := by
  rw [row_weight_product_assoc, mul_assoc]

section NormalizedReflection

/-- The actual weight-conjugate transpose, before reversing stage indices.
With nonzero individual weights this is `B⁻¹ Aᵀ B`, for `B = diag b`. -/
def normalizedReflection {I : Type*} (A : Matrix I I K) (b : I → K) : Matrix I I K :=
  fun i j => (b i)⁻¹ * (A j i * b j)

theorem normalizedReflection_matrix [DecidableEq ι] (A : Matrix ι ι K) (b : ι → K) :
    normalizedReflection A b =
      Matrix.diagonal (fun i => (b i)⁻¹) * Aᵀ * Matrix.diagonal b := by
  ext i j
  simp [normalizedReflection, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]

theorem weight_normalizedReflection (A : Matrix ι ι K) (b : ι → K)
    (live : ∀ i, b i ≠ 0) (v : ι → K) :
    diag b (mat (normalizedReflection A b) v) = mat A.transpose (diag b v) := by
  funext i
  simp only [diag_apply, mat_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    normalizedReflection, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← mul_assoc, mul_inv_cancel₀ (live i), one_mul]

theorem normalizedReflection_nodes (A : Matrix ι ι K) (b : ι → K)
    (live : ∀ i, b i ≠ 0) (aligned : reflectedStageRow A b 0 = 0) :
    nodes (normalizedReflection A b) = reflectedClock A := by
  have d : mat A.transpose b = diag b (reflectedClock A) := by
    have w0 : reflectedStageWeight A b 0 = b := by
      funext i
      simp [reflectedStageWeight]
    have w1 : reflectedStageWeight A b 1 = diag b (reflectedClock A) := by
      funext i
      simp [reflectedStageWeight]
    simpa only [reflectedStageRow, Nat.zero_add, Nat.cast_one, one_smul, sub_eq_zero,
      w0, w1, mat_apply] using aligned
  have h := weight_normalizedReflection A b live 1
  have seed : diag b (1 : ι → K) = b := by
    funext i
    simp
  rw [seed, d] at h
  funext i
  exact mul_left_cancel₀ (live i) (congrFun h i)

/-- Actual weighted transpose identity. The clock and order premises are
not needed to move this primitive across the weighted stage pairing. -/
theorem row_weight_normalizedReflection (A : Matrix ι ι K) (b : ι → K)
    (live : ∀ i, b i ≠ 0) (x y : ι → K) :
    row (diag b (mat (normalizedReflection A b) x)) y =
      row (diag b x) (mat A y) := by
  rw [weight_normalizedReflection A b live, Reverse.row_mat_transpose]

omit [Fintype ι] in
private theorem weight_clock_comm (b c v : ι → K) :
    diag b (diag c v) = diag c (diag b v) := by
  funext i
  simp only [diag_apply, mul_left_comm]

variable {s : ℕ} {M : Matrix (Fin s) (Fin s) K} {wgt : Fin s → K}

private theorem reverseWordDefect_mono :
    Monotone (reverseWordDefect M wgt) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact bot_le
  | succ n => exact Reverse.adjointFlag_le_succ (Reverse.monomialCredit M wgt) n

private theorem reverseWordDefect_grow {r : ℕ} {v : Fin s → K}
    (hv : v ∈ reverseWordDefect M wgt r) :
    mat M.transpose v ∈ reverseWordDefect M wgt (r+1) ∧
      diag (reflectedClock M) v ∈ reverseWordDefect M wgt (r+1) := by
  cases r with
  | zero =>
    have z : v = 0 := hv
    simp [z]
  | succ n =>
    exact ⟨Reverse.adjointFlag_transpose (Reverse.monomialCredit M wgt) n
      (Submodule.mem_map_of_mem hv), Reverse.adjointFlag_clock (Reverse.monomialCredit M wgt) n
      (Submodule.mem_map_of_mem hv)⟩

private theorem reflectedStageRow_mem_reverseWordDefect (r : ℕ) :
    reflectedStageRow M wgt r ∈ reverseWordDefect M wgt (r+1) := by
  cases r with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ n =>
    exact Reverse.adjointFlag_credit (Reverse.monomialCredit M wgt) n
      (Reverse.monomial_mem_credit n (n+1) le_rfl)

/-- Divergence of a normalized reflected word from its own clock monomial
lands in the existing unnormalized reverse flag at the exact grade. -/
theorem weight_normalizedReflection_word_defect
    (live : ∀ i, wgt i ≠ 0) (aligned : reflectedStageRow M wgt 0 = 0)
    {t : FiniteRootedTree} (ht : ACWordTree t) {r : ℕ} (grade : (t.order : ℕ) = r+1) :
    diag wgt (normTree (normalizedReflection M wgt) t) - reflectedStageWeight M wgt r ∈
      reverseWordDefect M wgt r := by
  induction ht generalizing r with
  | leaf =>
    have zr : r = 0 := by simp [order] at grade; omega
    subst r
    change _ = 0
    funext i
    simp [reflectedStageWeight]
  | @clock t ht ih =>
    have pos := t.order.pos
    simp only [order, PNat.add_coe, PNat.one_coe] at grade
    have g : (t.order : ℕ) = (r-1)+1 := by omega
    have rpos : r-1+1 = r := by omega
    have e : diag (reflectedClock M) (reflectedStageWeight M wgt (r-1)) =
        reflectedStageWeight M wgt r := by
      conv_rhs => rw [← rpos]
      funext i
      simp only [diag_apply, reflectedStageWeight, pow_succ]
      ring
    have h := (reverseWordDefect_grow (ih g)).2
    rw [map_sub, e, rpos] at h
    simpa only [normTree_clock, normalizedReflection_nodes M wgt live aligned, weight_clock_comm]
      using h
  | @primitive t ht ih =>
    have pos := t.order.pos
    simp only [order, PNat.add_coe, PNat.one_coe] at grade
    have g : (t.order : ℕ) = (r-1)+1 := by omega
    have rpos : r-1+1 = r := by omega
    have h := (reverseWordDefect_grow (ih g)).1
    have d := reflectedStageRow_mem_reverseWordDefect (M:=M) (wgt:=wgt) (r-1)
    have eq :
        diag wgt (normTree (normalizedReflection M wgt) (leaf ◂ t)) -
            reflectedStageWeight M wgt r =
          ((t.order : ℕ) : K) •
            mat M.transpose (diag wgt (normTree (normalizedReflection M wgt) t) -
              reflectedStageWeight M wgt (r-1)) + reflectedStageRow M wgt (r-1) := by
      rw [normTree_unary, map_smul, weight_normalizedReflection M wgt live, map_sub,
        smul_sub, reflectedStageRow, ← mat_apply, rpos, g, rpos]
      abel
    rw [eq]
    simpa only [rpos] using (reverseWordDefect M wgt (r-1+1)).add_mem
      ((reverseWordDefect M wgt (r-1+1)).smul_mem ((t.order : ℕ) : K) h) d


/-- Normalized word differences transport through the actual weight
diagonal. This direction needs neither order nor factorial division. -/
theorem map_normalizedReflection_acWordZeroSpace_le
    (live : ∀ i, wgt i ≠ 0) (aligned : reflectedStageRow M wgt 0 = 0) (ℓ : ℕ) :
    (acWordZeroSpace (normalizedReflection M wgt) ℓ).map (diag wgt) ≤ reverseWordDefect M wgt ℓ := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,paid,rfl⟩
  let r := (t.order : ℕ)-1
  have g : (t.order : ℕ) = r+1 := by
    have h := t.order.pos
    dsimp [r]
    omega
  have gu : (u.order : ℕ) = r+1 := by rwa [←he]
  have v := weight_normalizedReflection_word_defect live aligned ht g
  have w := weight_normalizedReflection_word_defect live aligned hu gu
  have d := (reverseWordDefect M wgt r).sub_mem v w
  rw [sub_sub_sub_cancel_right] at d
  change diag wgt (normTree _ t - normTree _ u) ∈ reverseWordDefect M wgt ℓ
  rw [map_sub]
  exact reverseWordDefect_mono (by omega : r ≤ ℓ) d

private theorem weight_normalizedReflection_model {ℓ : ℕ} {y : Fin s → K}
    (live : ∀ i, wgt i ≠ 0) (aligned : reflectedStageRow M wgt 0 = 0)
    (w : Fin (ℓ+1) → K)
    (hy : y - coeffEval (normalizedReflection M wgt) ℓ w ∈
      acWordZeroSpace (normalizedReflection M wgt) ℓ) :
    diag wgt y - (∑ j, w j • reflectedStageWeight M wgt j.val) ∈ reverseWordDefect M wgt ℓ := by
  have hw := map_normalizedReflection_acWordZeroSpace_le live aligned ℓ
    (Submodule.mem_map_of_mem hy)
  have eval : diag wgt (coeffEval (normalizedReflection M wgt) ℓ w) =
      ∑ j, w j • reflectedStageWeight M wgt j.val := by
    rw [coeffEval_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, normTree_clockTree, normalizedReflection_nodes M wgt live aligned]
    rfl
  rwa [map_sub, eval] at hw

/-- The existing ordinary-rooted/opposite-word terminal probe, now on the
actual normalized reflected tableau and its own model coefficients. -/
theorem rooted_normalized_opposite_word_pair {h ℓ : ℕ} {x y : Fin s → K}
    (ho : HasOrder p M wgt) (live : ∀ i, wgt i ≠ 0)
    (aligned : reflectedStageRow M wgt 0 = 0) {P : K[X]} (dP : P.natDegree ≤ h)
    (hx : x - evalNodes M P ∈ zeroSpace M h) (w : Fin (ℓ+1) → K)
    (hy : y - coeffEval (normalizedReflection M wgt) ℓ w ∈
      acWordZeroSpace (normalizedReflection M wgt) ℓ) (pay : h+ℓ+1 ≤ p) :
    row (diag wgt y) x = ∑ j, w j * (primitive ((1-X)^j.val * P)).eval 1 := by
  exact rooted_opposite_word_pair ho dP hx w (weight_normalizedReflection_model live aligned w hy) pay


/-- The terminal reflected advance: pay one actual normalized primitive
from a low word-model input against an original rooted model. No model
agreement at the advanced grade and no reflected ordinary order is used. -/
theorem rooted_normalized_opposite_word_advance_pair {h ℓ : ℕ} {x y : Fin s → K}
    (ho : HasOrder p M wgt) (live : ∀ i, wgt i ≠ 0)
    (aligned : reflectedStageRow M wgt 0 = 0) {P : K[X]} (dP : P.natDegree ≤ h)
    (hx : x - evalNodes M P ∈ zeroSpace M h) (w : Fin (ℓ+1) → K)
    (hy : y - coeffEval (normalizedReflection M wgt) ℓ w ∈
      acWordZeroSpace (normalizedReflection M wgt) ℓ) (pay : h+ℓ+2 ≤ p) :
    row (diag wgt (mat (normalizedReflection M wgt) y)) x =
      ∑ j, w j / ((j.val+1 : ℕ) : K) * (primitive ((1-X)^(j.val+1) * P)).eval 1 := by
  have mem := mem_rooted_polynomial_model dP hx
  rw [row_weight_normalizedReflection M wgt live,
    rooted_opposite_word_expand ho (mat_treeSpace M h mem) w
      (weight_normalizedReflection_model live aligned w hy) (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have moment := reflectedStageRow_treeSpace ho h j.val (by omega) mem
  have mz := LinearMap.mem_ker.mp moment
  rw [reflectedStageRow_pair, sub_eq_zero] at mz
  have read : row (reflectedStageWeight M wgt j.val) (mat M x) =
      (primitive ((1-X)^(j.val+1) * P)).eval 1 / ((j.val+1 : ℕ) : K) := by
    apply (eq_div_iff (ho.natCast_isUnit (by omega) (by omega)).ne_zero).mpr
    rw [mul_comm, reflectedStageWeight_row, mz,
      reflectedProbe_primitive_of_defect ho 0 (j.val+1) (by omega) dP hx, pow_zero, one_mul]
  rw [read]
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem evalNodes_ofFn_eq_coeffEval [DecidableEq K] (T : Matrix (Fin s) (Fin s) K) {ℓ : ℕ}
    (w : Fin (ℓ+1) → K) : evalNodes T (ofFn (ℓ+1) w) = coeffEval T ℓ w := by
  rw [ofFn_eq_sum_monomial, map_sum, coeffEval_apply]
  exact Finset.sum_congr rfl (fun i _ => evalNodes_monomial _ _ _)

private theorem reflected_monomial_sum {ℓ : ℕ} (n : Fin (ℓ+1) → ℕ)
    (w : Fin (ℓ+1) → K) (P : K[X]) :
    (primitive (((∑ j, monomial (n j) (w j)).comp (1-X)) * P)).eval 1 =
      ∑ j, w j * (primitive ((1-X)^(n j) * P)).eval 1 := by
  change (primitive ((compRingHom (1-X)) (∑ j, monomial (n j) (w j)) * P)).eval 1 = _
  rw [map_sum, Finset.sum_mul, map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  change (primitive ((monomial (n j) (w j)).comp (1-X) * P)).eval 1 = _
  rw [monomial_comp, mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, Polynomial.eval_smul,
    smul_eq_mul]

/-- Write the actual normalized word model as a polynomial in the
reflected tableau's clocks, then transport its scalar model by `X ↦ 1-X`. -/
theorem rooted_normalized_opposite_polynomial_pair {h ℓ : ℕ} {x y : Fin s → K}
    (ho : HasOrder p M wgt) (live : ∀ i, wgt i ≠ 0)
    (aligned : reflectedStageRow M wgt 0 = 0) {P Q : K[X]}
    (dP : P.natDegree ≤ h) (dQ : Q.natDegree ≤ ℓ)
    (hx : x - evalNodes M P ∈ zeroSpace M h)
    (hy : y - evalNodes (normalizedReflection M wgt) Q ∈
      acWordZeroSpace (normalizedReflection M wgt) ℓ) (pay : h+ℓ+1 ≤ p) :
    row (diag wgt y) x = (primitive (Q.comp (1-X) * P)).eval 1 := by
  classical
  let w := toFn (ℓ+1) Q
  have rep : ofFn (ℓ+1) w = Q := ofFn_comp_toFn_eq_id_of_natDegree_lt (dQ.trans_lt (Nat.lt_succ_self ℓ))
  rw [← rep, evalNodes_ofFn_eq_coeffEval] at hy
  rw [rooted_normalized_opposite_word_pair ho live aligned dP hx w hy pay,
    ← rep, ofFn_eq_sum_monomial, reflected_monomial_sum]

/-- The terminal original advance needs only a low rooted input and a
genuine normalized word test. No reflected model of the advanced column
and no reflected ordinary order is assumed. -/
theorem rooted_normalized_opposite_polynomial_forward_advance_pair {h ℓ : ℕ}
    {x y : Fin s → K} (ho : HasOrder p M wgt) (live : ∀ i, wgt i ≠ 0)
    (aligned : reflectedStageRow M wgt 0 = 0) {P Q : K[X]}
    (dP : P.natDegree ≤ h) (dQ : Q.natDegree ≤ ℓ)
    (hx : x - evalNodes M P ∈ zeroSpace M h)
    (hy : y - evalNodes (normalizedReflection M wgt) Q ∈
      acWordZeroSpace (normalizedReflection M wgt) ℓ) (pay : h+ℓ+2 ≤ p) :
    row (diag wgt y) (mat M x) = (primitive (Q.comp (1-X) * primitive P)).eval 1 :=
  rooted_normalized_opposite_polynomial_pair ho live aligned
    (primitive_natDegree_le dP) dQ (rooted_polynomial_model_advance ho dP hx (by omega)) hy
    (by omega)

/-- Polynomial form of the actual terminal reflected advance.
The primitive is taken in the reflected variable before substitution. -/
theorem rooted_normalized_opposite_polynomial_advance_pair {h ℓ : ℕ} {x y : Fin s → K}
    (ho : HasOrder p M wgt) (live : ∀ i, wgt i ≠ 0)
    (aligned : reflectedStageRow M wgt 0 = 0) {P Q : K[X]}
    (dP : P.natDegree ≤ h) (dQ : Q.natDegree ≤ ℓ)
    (hx : x - evalNodes M P ∈ zeroSpace M h)
    (hy : y - evalNodes (normalizedReflection M wgt) Q ∈
      acWordZeroSpace (normalizedReflection M wgt) ℓ) (pay : h+ℓ+2 ≤ p) :
    row (diag wgt (mat (normalizedReflection M wgt) y)) x =
      (primitive ((primitive Q).comp (1-X) * P)).eval 1 := by
  classical
  let w := toFn (ℓ+1) Q
  have rep : ofFn (ℓ+1) w = Q := ofFn_comp_toFn_eq_id_of_natDegree_lt (dQ.trans_lt (Nat.lt_succ_self ℓ))
  rw [← rep, evalNodes_ofFn_eq_coeffEval] at hy
  rw [rooted_normalized_opposite_word_advance_pair ho live aligned dP hx w hy pay,
    ← rep, ofFn_eq_sum_monomial, map_sum]
  simp only [primitive_monomial, reflected_monomial_sum]

/-- Concrete terminal product for mixed pairing: both actual factors
have original rooted models and the actual test has a normalized word
model. No model at the product grade is assumed on the reflected side. -/
theorem rooted_normalized_opposite_polynomial_product_pair {h k ℓ : ℕ}
    {x y z : Fin s → K} (ho : HasOrder p M wgt) (live : ∀ i, wgt i ≠ 0)
    (aligned : reflectedStageRow M wgt 0 = 0) {P Q R : K[X]}
    (dP : P.natDegree ≤ h) (dQ : Q.natDegree ≤ k) (dR : R.natDegree ≤ ℓ)
    (hx : x - evalNodes M P ∈ zeroSpace M h) (hy : y - evalNodes M Q ∈ zeroSpace M k)
    (hz : z - evalNodes (normalizedReflection M wgt) R ∈
      acWordZeroSpace (normalizedReflection M wgt) ℓ) (pay : h+k+ℓ+1 ≤ p) :
    row (diag wgt z) (x*y) = (primitive ((P*Q)*R.comp (1-X))).eval 1 := by
  rw [mul_comm (P*Q)]
  exact rooted_normalized_opposite_polynomial_pair ho live aligned
    (natDegree_mul_le_of_le dP dQ) dR
    (rooted_polynomial_model_mul ho dP dQ hx hy (by omega)) hz pay

end NormalizedReflection

end RKResearch.Certified.Graded
