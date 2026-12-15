module

public import RKCert.ReviewedNative.ACWordDIRKUniform
public import RKCert.ReviewedNative.ComplementaryMoments

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A split reflected primitive on the physical word spaces

Both scalar models use powers of 1−x. Their remainders are actual forward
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

private theorem reflected_advance {v : Fin s → K} (hv : v ∈ acWordSpace A h) (r : ℕ) :
    diag (reflectedClock A ^ r) v ∈ acWordSpace A (h+r) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.add_zero]
    change (1 : Fin s → K) * v ∈ acWordSpace A h
    rwa [one_mul]
  | succ r ih =>
    rw [pow_succ']
    change reflectedClock A * reflectedClock A ^ r * v ∈ acWordSpace A (h+r+1)
    rw [mul_assoc]
    exact one_sub_diag_acWordSpace A (h+r) ih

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

private theorem reflected_expand (ho : HasACWordOrder p A b)
    (hx : x ∈ acWordSpace A h)
    (hy : y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ)
    (pay : ℓ+h+1 ≤ p) :
    row y x = ∑ j, w j * row (reflectedStageWeight A b j.val) x := by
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
  rw [reflected_expand ho (mem_acWordSpace_of_reflected_model hx) hy pay]
  apply Finset.sum_congr rfl
  intro j _
  rw [reflected_read ho hx j.val (by have := j.isLt; omega)]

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
  rw [reflected_expand ho mem hy (by omega)]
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

end RKResearch.Certified.Graded
