module

public import RKCert.ReviewedNative.ACWordDIRKUniform
public import RKCert.ReviewedNative.ComplementaryMoments

import Mathlib.Algebra.Polynomial.OfFn
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A split reflected primitive on the physical word spaces

The scalar models use either c or 1−c. Their remainders are actual forward
word differences and the adjoint flag, not assumed moment identities. -/

namespace RKResearch.Certified.Graded

open RKResearch Chronological Reverse
open scoped BigOperators Matrix

variable {K : Type*} [Field K] {s p h ℓ L : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b x y : Fin s → K}
    {u : Fin (h+1) → K} {w : Fin (ℓ+1) → K}

/-- Index the physical backward defect by grade; the first seed has grade one. -/
noncomputable def reverseWordDefect (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) :
    ℕ → Submodule K (Fin s → K)
  | 0 => ⊥
  | j+1 => primitiveBack A b j

open Polynomial in
/-- Same-degree transport between direct and reflected clock coefficients,
also for polynomial rows with arbitrary coordinate weights. -/
theorem exists_weighted_clock_reflection {ι R : Type*} [CommRing R] {n : ℕ}
    (c m : ι → R) (a : Fin (n+1) → R) :
    ∃ v : Fin (n+1) → R, (∑ k, v k • (m * (1 - c) ^ k.val)) =
      ∑ k, a k • (m * c ^ k.val) := by
  classical
  let P : R[X] := ofFn _ a
  let Q := P.comp (1 - X)
  have aff : (1 - X : R[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have degree : Q.natDegree < n+1 := (natDegree_comp_le.trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left P.natDegree aff)).trans_lt
      (ofFn_natDegree_lt (Nat.succ_pos n) a)
  have eval (u : Fin (n+1) → R) (z : R) : (ofFn _ u).eval z = ∑ k, u k * z^k.val := by
    simp only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
  let v := toFn (n+1) Q
  refine ⟨v, funext fun i => ?_⟩
  have e : (∑ k, v k * (1-c i)^k.val) = ∑ k, a k * (c i)^k.val := by
    rw [← eval v (1 - c i), show ofFn (n+1) v = Q from
      ofFn_comp_toFn_eq_id_of_natDegree_lt degree]
    simpa only [Q, eval_comp, eval_sub, eval_one, eval_X, sub_sub_cancel] using eval a (c i)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    Pi.pow_apply, Pi.sub_apply, Pi.one_apply, mul_left_comm _ (m i), ← Finset.mul_sum]
    using congrArg (m i * ·) e

/-- Use the real terminal stage to kill every graded reverse defect there
and on all later stages. No other row needs to satisfy a seed equation. -/
theorem Reverse.LastActive.dirk_reverseWordDefect_tail_of_explicit_one {t : Fin s}
    (L : LastActive b t) (ha : A.IsLowerTriangular)
    (diagonal : A t t = 0) (clock : nodes A t = 1) (n : ℕ) :
    reverseWordDefect A b n ≤ tailZero t := by
  cases n with
  | zero => exact bot_le
  | succ n => exact L.dirk_primitiveBack_tail_of_explicit_one ha diagonal clock n

private theorem graded_clock_pow (D : ℕ → Submodule K (Fin s → K)) (c : Fin s → K)
    (step : ∀ j, D j ≤ (D (j+1)).comap (diag c)) {v : Fin s → K}
    (hv : v ∈ D h) (r : ℕ) : diag (c ^ r) v ∈ D (h+r) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.add_zero]
    change (1 : Fin s → K) * v ∈ D h
    rwa [one_mul]
  | succ r ih =>
    rw [pow_succ']
    change c * c ^ r * v ∈ D (h+r+1)
    rw [mul_assoc]
    exact step (h+r) ih

private theorem reflected_advance {v : Fin s → K} (hv : v ∈ acWordSpace A h) (r : ℕ) :
    diag (reflectedClock A ^ r) v ∈ acWordSpace A (h+r) :=
  graded_clock_pow _ _ (one_sub_diag_acWordSpace A) hv r

private theorem reflected_shift (r d : ℕ) (v : Fin s → K) :
    row (reflectedStageWeight A b r) (diag (reflectedClock A ^ d) v) =
      row (reflectedStageWeight A b (d+r)) v := by
  simp only [row_apply, dotProduct, reflectedStageWeight, diag_apply, Pi.pow_apply, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

private theorem reflected_read (ho : HasACWordOrder p A b)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (d : ℕ) (pay : d+h+1 ≤ p) :
    row (reflectedStageWeight A b d) x =
      ∑ k, u k / ((d+k.val+1 : ℕ) : K) := by
  have kill (r m : ℕ) (paid : r+m+h+1 ≤ p) :
      reflectedProbe A b r m (x - ∑ k, u k • reflectedClock A ^ k.val) = 0 := by
    induction m generalizing r with
    | zero =>
      rw [reflectedProbe_zero_right]
      exact ho.zeroSpace_le_probe_ker (j:=h) (k:=r) (by omega) hx
    | succ m ih =>
      rw [reflectedProbe_succ_right, ih r (by omega), ih (r+1) (by omega), sub_self]
  have z := kill 0 d (by omega)
  simp only [reflectedProbe, pow_zero, mul_one, map_sub, sub_eq_zero, map_sum,
    map_smul, smul_eq_mul] at z
  refine z.trans (Finset.sum_congr rfl ?_)
  intro k _
  rw [div_eq_mul_inv]
  apply congrArg (u k * ·)
  have mass := ho.reflected_power_mass (d+k.val) (by have := k.isLt; omega)
  simpa only [reflectedProbe, row_apply, dotProduct, pow_zero, Pi.one_apply,
    Pi.pow_apply, pow_add, mul_one, mul_assoc] using eq_inv_of_mul_eq_one_right mass

/-- The forward reflected model reads a clock law with masses bᵢxᵢ. -/
theorem HasACWordOrder.reflected_model_moment (ho : HasACWordOrder p A b)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (d : ℕ) (pay : h+d+1 ≤ p) :
    (∑ i, b i * x i * (reflectedClock A i)^d) = reflectedMoment u d := by
  calc
    _ = row (reflectedStageWeight A b d) x := by
      simp only [row_apply, dotProduct, reflectedStageWeight]
      exact Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
    _ = reflectedMoment u d := reflected_read ho hx d (by omega)

/-- A column given by its reflected coefficients modulo the forward defects
still belongs to the actual raw word space, without any order assumption. -/
theorem mem_acWordSpace_of_reflected_model
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h) :
    x ∈ acWordSpace A h := by
  have sub : acWordZeroSpace A h ≤ acWordSpace A h :=
    le_sup_right.trans (acWordMidpoint_le_wordSpace A (le_refl h))
  have powers (r : ℕ) : reflectedClock A ^ r ∈ acWordSpace A r := by
    induction r with
    | zero => simpa using Φ_mem_acWordSpace A (j:=0) ACWordTree.leaf (by decide)
    | succ r ih => rw [pow_succ']; exact one_sub_diag_acWordSpace A r ih
  have mem := sub hx
  suffices e : (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordSpace A h by
    simpa only [sub_add_cancel] using (acWordSpace A h).add_mem mem e
  apply (acWordSpace A h).sum_mem
  intro k _
  exact (acWordSpace A h).smul_mem _
    (acWordSpace_mono A (by have := k.isLt; omega) (powers k.val))

private theorem reverseModel_expand {g : Fin (ℓ+1) → Fin s → K}
    (ho : HasACWordOrder p A b)
    (hx : x ∈ acWordSpace A h)
    (hy : y - (∑ j, w j • g j) ∈ reverseWordDefect A b ℓ)
    (pay : ℓ+h+1 ≤ p) :
    row y x = ∑ j, w j * row (g j) x := by
  have ann : reverseWordDefect A b ℓ ≤ annih (acWordSpace A h) := by
    cases ℓ with
    | zero => exact bot_le
    | succ m => exact primitiveBack_acWord_annih ho h m (by omega)
  have z := mem_annih.mp (ann hy) x hx
  rw [row_apply, sub_dotProduct, sub_eq_zero] at z
  refine z.trans ?_
  rw [dotProduct_comm, ← row_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, row_apply, dotProduct_comm, ← row_apply]

/-- Ordinary stage pairing of the two reflected models. Either pure defect
annihilates the whole opposite space at the paid grade. -/
theorem HasACWordOrder.reflected_pair (ho : HasACWordOrder p A b)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (hy : y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ)
    (pay : ℓ+h+1 ≤ p) :
    row y x = ∑ j, w j * (∑ k, u k / ((j.val+k.val+1 : ℕ) : K)) := by
  rw [reverseModel_expand ho (mem_acWordSpace_of_reflected_model hx) hy pay]
  apply Finset.sum_congr rfl
  intro j _
  rw [reflected_read ho hx j.val (by have := j.isLt; omega)]

/-- Shifting the reflected clock in the zero-primitive pairing spends
only the shift itself. -/
theorem HasACWordOrder.reflected_clock_pair (ho : HasACWordOrder p A b)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (hy : y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ)
    (d : ℕ) (pay : d+ℓ+h+1 ≤ p) :
    row y (diag (reflectedClock A ^ d) x) =
      ∑ j, w j * reflectedMoment u (d+j.val) := by
  have mem := reflected_advance (mem_acWordSpace_of_reflected_model hx) d
  rw [reverseModel_expand ho mem hy (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  rw [reflected_shift, reflected_read ho hx _ (by have := j.isLt; omega), reflectedMoment]

/-- Equation (4): the split stage pairing is exactly the double Cauchy sum.
Only the total grade is charged. No triangularity or diagonal condition is used. -/
theorem HasACWordOrder.reflected_primitive_pair (ho : HasACWordOrder p A b)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (hy : y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ)
    (n d : ℕ) (hd : d ≤ n) (pay : n+ℓ+h+2 ≤ p) :
    row y (diag (reflectedClock A ^ d) (mat A (diag (reflectedClock A ^ (n-d)) x))) =
      ∑ j, w j / ((d+j.val+1 : ℕ) : K) *
        (∑ k, u k / ((n+1+j.val+k.val+1 : ℕ) : K)) := by
  let v := diag (reflectedClock A ^ (n-d)) x
  have hv : v ∈ acWordSpace A (h+(n-d)) := reflected_advance (mem_acWordSpace_of_reflected_model hx) _
  have mem := reflected_advance
    (show mat A v ∈ acWordSpace A (h+(n-d)+1) from mat_acWordSpace A _ hv) d
  rw [reverseModel_expand ho mem hy (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have seed (r : ℕ) : reflectedStageRow A b r ∈ primitiveBack A b r := by
    cases r with
    | zero => exact Submodule.mem_span_singleton_self _
    | succ i => exact adjointFlag_credit (monomialCredit A b) i (monomial_mem_credit i (i+1) le_rfl)
  have step := mem_annih.mp
    (primitiveBack_acWord_annih ho (h+(n-d)) (d+j.val) (by omega) (seed _)) v hv
  rw [reflectedStageRow_pair, sub_eq_zero] at step
  simp only [reflectedProbe, pow_zero, mul_one] at step
  change ((d+j.val+1 : ℕ) : K) * row (reflectedStageWeight A b (d+j.val)) (mat A v) =
    row (reflectedStageWeight A b (d+j.val+1)) (diag (reflectedClock A ^ (n-d)) x) at step
  rw [reflected_shift, show n-d+(d+j.val+1) = n+1+j.val by omega,
    reflected_read ho hx (n+1+j.val) (by omega)] at step
  rw [reflected_shift, div_mul_eq_mul_div]
  symm
  apply (div_eq_iff (ho.hasQuadratureOrder.isUnit (n:=d+j.val+1) (by omega) (by omega)).ne_zero).mpr
  rw [mul_assoc, mul_comm (row _ _), step]

/-- A nonzero reverse model and zero physical tests force the forward model
to vanish, using exactly the same coefficient budget as the scalar lemma. -/
theorem HasACWordOrder.reflected_primitive_separates (ho : HasACWordOrder p A b)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (hy : y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ)
    (hh : h ≤ L) (hℓ : ℓ ≤ L) (pay : L+ℓ+h+2 ≤ p) (hw : w ≠ 0)
    (test : ∀ n d : ℕ, d ≤ n → n ≤ L →
      row y (diag (reflectedClock A ^ d) (mat A (diag (reflectedClock A ^ (n-d)) x))) = 0) :
    u = 0 := by
  apply Chronological.reflected_primitive_separates
    (fun _ hr hp => (ho.hasQuadratureOrder.isUnit hr hp).ne_zero) hh hℓ pay w u hw
  intro n d hd hn
  exact (ho.reflected_primitive_pair hx hy n d hd (by omega)).symm.trans (test n d hd hn)

section Mirror

/-! Reverse chronology reflects the clock, not the tableau row sums.
For the mirrored scalar tests keep the original matrix A and use c as
the reflected clock of the larger-grade reverse model. -/

/-- A row monomial in the original clock, with its original seed weights. -/
abbrev directStageWeight (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K)
    (r : ℕ) : Fin s → K := fun i => b i * (nodes A i)^r

private theorem direct_defect_zero {v : Fin s → K} {j : ℕ}
    (ho : HasACWordOrder p A b) (hv : v ∈ acWordZeroSpace A j)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (pay : h+j+1 ≤ p) : row y v = 0 := by
  have raw := mem_acWordSpace_of_reflected_model (A := A)
    (u := (0 : Fin (j+1) → K)) (x := v)
    (by simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] using hv)
  rw [reverseModel_expand ho raw hy pay]
  apply Finset.sum_eq_zero
  intro k _
  have z : probe A b k.val v = 0 :=
    ho.zeroSpace_le_probe_ker (j := j) (k := k.val) (by have := k.isLt; omega) hv
  exact mul_eq_zero_of_right _ z

private theorem direct_read_power (ho : HasACWordOrder p A b)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (d : ℕ) (pay : h+d+1 ≤ p) :
    row y (nodes A ^ d) = reflectedMoment u d := by
  have one : (1 : Fin s → K) ∈ acWordSpace A 0 := by
    simpa only [Φ] using Φ_mem_acWordSpace A (j := 0) ACWordTree.leaf (by decide)
  have mem : nodes A ^ d ∈ acWordSpace A d := by
    have e := graded_clock_pow (acWordSpace A) (nodes A) (diag_acWordSpace A) one d
    change nodes A ^ d * 1 ∈ acWordSpace A (0+d) at e
    simpa only [mul_one, Nat.zero_add] using e
  rw [reverseModel_expand ho mem hy (by omega), reflectedMoment]
  apply Finset.sum_congr rfl
  intro k _
  have q := ho.hasQuadratureOrder (d+k.val) (by have := k.isLt; omega)
  rw [div_eq_mul_inv]
  apply congrArg (u k * ·)
  apply eq_inv_of_mul_eq_one_right
  convert q using 1
  simp only [row_apply, dotProduct, directStageWeight, Pi.pow_apply, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- In reverse chronology the defect row already includes its weights. -/
theorem HasACWordOrder.mirrored_model_moment (ho : HasACWordOrder p A b)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (d : ℕ) (pay : h+d+1 ≤ p) :
    (∑ i, y i * (nodes A i)^d) = reflectedMoment u d := by
  simpa only [row_apply, dotProduct, Pi.pow_apply] using direct_read_power ho hy d pay

/-- A reverse model supported at original clock zero has only a pure
defect part. The positive clock probes read a square shifted moment test,
without any information about an endpoint weight. -/
theorem HasACWordOrder.mirrored_model_zero_of_clock_zero_support (ho : HasACWordOrder p A b)
    (pay : 2*h+2 ≤ p)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (support : ∀ i, nodes A i ≠ 0 → y i = 0) : u = 0 := by
  refine funext (moments_detect_of_units (fun _ hn hp => (ho.hasQuadratureOrder.isUnit hn hp).ne_zero)
    (n:=h+1) (d:=2) (by decide) (by omega)
    (fun i j => by have := i.isLt; have := j.isLt; omega) u ?_)
  intro i
  have z : row y (nodes A ^ (i.val+1)) = 0 := by
    simp only [row_apply, dotProduct, Pi.pow_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : nodes A j = 0
    · rw [hj, zero_pow (Nat.succ_ne_zero _), mul_zero]
    · rw [support j hj, zero_mul]
  rw [direct_read_power ho hy (i.val+1) (by have := i.isLt; omega)] at z
  have shift (j : Fin (h+1)) : i.val+1+j.val+1 = i.val+j.val+2 := by omega
  simpa only [reflectedMoment, shift] using z

private theorem direct_pair_action (ho : HasACWordOrder p A b)
    (hx : x - (∑ j, w j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    {T : (Fin s → K) →ₗ[K] (Fin s → K)} {r : ℕ}
    (closed : acWordZeroSpace A ℓ ≤ (acWordZeroSpace A (ℓ+r)).comap T)
    (pay : h+(ℓ+r)+1 ≤ p) :
    row y (T x) = ∑ j, w j * row y (T (nodes A ^ j.val)) := by
  have e := direct_defect_zero ho (closed hx) hy pay
  simpa only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] using e

/-- Zero-primitive payment in reverse chronology uses powers of c and
the existing high reverse model, all in the original stage indices. -/
theorem HasACWordOrder.mirrored_clock_pair (ho : HasACWordOrder p A b)
    (hx : x - (∑ j, w j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (d : ℕ) (pay : d+ℓ+h+1 ≤ p) :
    row y (diag (nodes A ^ d) x) =
      ∑ j, w j * reflectedMoment u (d+j.val) := by
  rw [direct_pair_action ho hx hy (r := d)
    (fun _ hv => graded_clock_pow _ _ (diag_acWordZeroSpace A) hv d) (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  change w j * row y (nodes A ^ d * nodes A ^ j.val) = _
  rw [← pow_add, direct_read_power ho hy _ (by have := j.isLt; omega)]

/-- The mirrored one-primitive test is still a physical pairing with A.
It uses the genuine forward monomial defect for the low input and the
actual backward annihilator for the high output. -/
theorem HasACWordOrder.mirrored_primitive_pair (ho : HasACWordOrder p A b)
    (hx : x - (∑ j, w j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (n d : ℕ) (hd : d ≤ n) (pay : n+ℓ+h+2 ≤ p) :
    row y (diag (nodes A ^ (n-d)) (mat A (diag (nodes A ^ d) x))) =
      ∑ j, w j / ((d+j.val+1 : ℕ) : K) * reflectedMoment u (n+1+j.val) := by
  let T := (diag (nodes A ^ (n-d))).comp ((mat A).comp (diag (nodes A ^ d)))
  have closed : acWordZeroSpace A ℓ ≤ (acWordZeroSpace A (ℓ+(n+1))).comap T := by
    intro v hv
    have e := graded_clock_pow _ _ (diag_acWordZeroSpace A) hv d
    have f := mat_acWordZeroSpace ho (ℓ+d) (by omega) e
    have g := graded_clock_pow _ _ (diag_acWordZeroSpace A) f (n-d)
    change T v ∈ acWordZeroSpace A (ℓ+(n+1))
    simpa only [T, LinearMap.comp_apply, show ℓ+d+1+(n-d) = ℓ+(n+1) by omega] using g
  change row y (T x) = _
  rw [direct_pair_action ho hx hy closed (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have defect := graded_clock_pow _ _ (diag_acWordZeroSpace A)
    (monomialStageDefect_mem_acWordZeroSpace A (d+j.val)) (n-d)
  have zero := direct_defect_zero ho defect hy (by omega)
  change row y (diag (nodes A ^ (n-d))
    (((d+j.val+1 : ℕ) : K) • mat A (nodes A ^ (d+j.val)) - nodes A ^ (d+j.val+1))) = 0 at zero
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at zero
  have act : diag (nodes A ^ d) (nodes A ^ j.val) = nodes A ^ (d+j.val) := by
    change nodes A ^ d * nodes A ^ j.val = _
    rw [pow_add]
  have clock : diag (nodes A ^ (n-d)) (nodes A ^ (d+j.val+1)) = nodes A ^ (n+1+j.val) := by
    change nodes A ^ (n-d) * nodes A ^ (d+j.val+1) = _
    rw [← pow_add, show n-d+(d+j.val+1) = n+1+j.val by omega]
  rw [clock, direct_read_power ho hy _ (by omega)] at zero
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (ho.hasQuadratureOrder.isUnit (n := d+j.val+1) (by omega) (by omega)).ne_zero).mpr
  rw [mul_assoc, mul_comm (row _ _), ← zero]
  simp only [T, LinearMap.comp_apply, act]

end Mirror

end RKResearch.Certified.Graded
