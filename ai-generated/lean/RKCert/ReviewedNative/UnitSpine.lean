module

public import RKCert.ReviewedNative.CausalSuffix
public import RKCert.ReviewedNative.GradedPrefix
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! A small determining family for explicit tableaux with unit first subdiagonal.
All comparisons use raw native elementary weights; no factorial assumptions. -/

namespace RKResearch.Certified.UnitSpine

open FiniteRootedTree Graded
open scoped FiniteRootedTree Matrix

abbrev tall (i : ℕ) := tallTree i.succPNat

/-- A single fork between two tall branches, followed by r unary extensions. -/
def fork (i h : ℕ) : ℕ → FiniteRootedTree
  | 0 => tall i # tall h
  | r+1 => .leaf ◂ fork i h r

theorem order_fork (i h r : ℕ) : ((fork i h r).order : ℕ) = 1+i+h+r := by
  induction r with
  | zero =>
    have pos : (1 : ℕ+) < i.succPNat + h.succPNat := by
      change 1 < ((i.succPNat + h.succPNat : ℕ+) : ℕ)
      rw [PNat.add_coe, Nat.succPNat_coe, Nat.succPNat_coe]
      omega
    simp only [fork, tall, order_rootedSum, order_tallTree, PNat.sub_coe,
      ite_eq_left pos, PNat.add_coe, PNat.one_coe, Nat.succPNat_coe]
    omega
  | succ r ih =>
    rw [fork, order, PNat.add_coe, order, PNat.one_coe, ih]
    omega

variable {R : Type*} {n : ℕ}

section Semiring
variable [CommSemiring R] {A B : Matrix (Fin n) (Fin n) R}

structure Spine (A : Matrix (Fin n) (Fin n) R) : Prop where
  strict : ∀ i j, i ≤ j → A i j = 0
  edge : ∀ i j : Fin n, i.val = j.val+1 → IsUnit (A i j)

theorem Φ_tall (A : Matrix (Fin n) (Fin n) R) (i : ℕ) :
    Φ (tall i) A = A^i *ᵥ 1 := by
  simpa only [Nat.succPNat_coe, Nat.succ_sub_one] using Φ_tallTree i.succPNat A

theorem Φ_fork (A : Matrix (Fin n) (Fin n) R) (i h r : ℕ) :
    Φ (fork i h r) A = A^r *ᵥ (Φ (tall i) A * Φ (tall h) A) := by
  induction r with
  | zero => rw [fork, Φ_rootedSum, pow_zero, Matrix.one_mulVec]
  | succ r ih => rw [fork, Φ, Φ, one_mul, ih, Matrix.mulVec_mulVec, ← pow_succ']

theorem Spine.tall_zero (a : Spine A) (k : ℕ) (i : Fin n) (lt : i.val < k) :
    Φ (tall k) A i = 0 := by
  rw [Φ_tall]
  exact CausalSuffix.pow_mulVec_prefix_zero (cut := 0) (v := 1)
    (fun x y _ => a.strict x y) (by intro j hj; omega) k i (by omega)

/-- A unit leading coefficient moves along the spine. -/
theorem Spine.front_unit (a : Spine A) {cut : ℕ} {v : Fin n → R}
    (zero : ∀ j : Fin n, j.val < cut → v j = 0)
    (front : ∀ j : Fin n, j.val = cut → IsUnit (v j))
    (k : ℕ) (i : Fin n) (hi : i.val = cut+k) : IsUnit ((A^k *ᵥ v) i) := by
  induction k generalizing i with
  | zero => rw [pow_zero, Matrix.one_mulVec]; exact front i hi
  | succ k ih =>
    let j : Fin n := ⟨cut+k, by omega⟩
    have hj : j.val = cut+k := rfl
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · exact (a.edge i j (by omega)).mul (ih j hj)
    · intro l _ ne
      by_cases hl : l.val < cut+k
      · rw [CausalSuffix.pow_mulVec_prefix_zero (fun x y _ => a.strict x y) zero k l hl,
          mul_zero]
      · rw [a.strict i l (by omega), zero_mul]

theorem Spine.tall_unit (a : Spine A) (i : Fin n) : IsUnit (Φ (tall i.val) A i) := by
  rw [Φ_tall]
  exact a.front_unit (cut := 0) (v := 1) (by intro j hj; omega)
    (fun _ _ => isUnit_one) i.val i (by omega)

private theorem weighted_mul {w x y u v : R} (e : w*x = w*y) (f : w*u = w*v) :
    w*(x*u) = w*(y*v) := by
  rw [← mul_assoc, e, mul_assoc, mul_left_comm w y, f, mul_left_comm y w]

/-- A single scalar killing all discrepancies on a prefix transports every
tree through that prefix, without any unit assumption. -/
theorem weighted_Φ (sa : ∀ i j, i ≤ j → A i j = 0) (sb : ∀ i j, i ≤ j → B i j = 0)
    {t : Fin n} {w : R} (same : ∀ k ≤ t, ∀ j, w*A k j = w*B k j)
    (T : FiniteRootedTree) : ∀ k ≤ t, w*Φ T A k = w*Φ T B k := by
  induction T with
  | leaf => intro k _; rfl
  | butcherProduct x y hx hy =>
    intro k kt
    rw [Φ, Φ, Pi.mul_apply, Pi.mul_apply]
    apply weighted_mul (hx k kt)
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases le_or_gt k j with kj | jk
    · rw [sa k j kj, sb k j kj, zero_mul, zero_mul]
    · exact weighted_mul (same k kt j) (hy j (jk.le.trans kt))

end Semiring

variable [CommRing R] {A B : Matrix (Fin n) (Fin n) R} {b c : Fin n → R}

theorem Spine.fork_zero (a : Spine A) (i h r : ℕ) (j : Fin n) (lt : j.val < h+r) :
    Φ (fork i h r) A j = 0 := by
  rw [Φ_fork]
  refine CausalSuffix.pow_mulVec_prefix_zero (cut := h) (fun x y _ => a.strict x y) ?_ r j lt
  intro l hl
  rw [Pi.mul_apply, a.tall_zero h l hl, mul_zero]

/-- Multiplication before the shift only samples the first live coordinate. -/
theorem Spine.fork_front (a : Spine A) (i : ℕ) (h t : Fin n) (ht : h ≤ t) :
    Φ (fork i h.val (t.val-h.val)) A t = Φ (tall t.val) A t * Φ (tall i) A h := by
  have z : ∀ j : Fin n, j.val < h.val+1 →
      (Φ (tall i) A * Φ (tall h.val) A - Φ (tall i) A h • Φ (tall h.val) A) j = 0 := by
    intro j hj
    rw [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases e : j = h
    · rw [e, sub_self]
    · rw [a.tall_zero h.val j (by omega), mul_zero, mul_zero, sub_self]
  have e := CausalSuffix.pow_mulVec_prefix_zero (fun x y _ => a.strict x y) z
    (t.val-h.val) t (by omega)
  have shift : A^(t.val-h.val) *ᵥ Φ (tall h.val) A = Φ (tall t.val) A := by
    rw [Φ_tall, Φ_tall, Matrix.mulVec_mulVec, ← pow_add,
      show t.val-h.val+h.val = t.val from Nat.sub_add_cancel ht]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, shift, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_eq_zero] at e
  rw [Φ_fork, e, mul_comm]

private theorem descend {P : Fin n → Prop}
    (step : ∀ i, (∀ j, i < j → P j) → P i) : ∀ i, P i := by
  suffices h : ∀ k : ℕ, ∀ i : Fin n, n ≤ i.val+k → P i from fun i => h n i (by omega)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih => intro i hi; exact step i fun j hj => ih j (by omega)

private theorem peel {f g : Fin n → R} (eq : (∑ j, f j) = ∑ j, g j)
    (i : Fin n) (off : ∀ j, j ≠ i → f j = g j) : f i = g i := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ ne => sub_eq_zero.mpr (off j ne))] at eq
  exact sub_eq_zero.mp eq

theorem weighted_entries (a : Spine A) (d : Spine B) {w : R} {t : Fin n}
    (same : ∀ i : ℕ, ∀ k ≤ t, w*Φ (tall i) A k = w*Φ (tall i) B k) :
    ∀ k ≤ t, ∀ j, w*A k j = w*B k j := by
  intro k kt
  apply descend
  intro j ih
  have next (M : Matrix (Fin n) (Fin n) R) :
      Φ (tall (j.val+1)) M = M *ᵥ Φ (tall j.val) M := by
    rw [Φ_tall, Φ_tall, pow_succ', Matrix.mulVec_mulVec]
  have eq := same (j.val+1) k kt
  rw [next, next, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
    Finset.mul_sum, Finset.mul_sum] at eq
  have changeSide (l : Fin n) :
      w*(B k l * Φ (tall j.val) B l) = w*(B k l * Φ (tall j.val) A l) := by
    rcases le_or_gt k l with kl | lk
    · rw [d.strict k l kl, zero_mul, zero_mul]
    · exact weighted_mul rfl (same j.val l (lk.le.trans kt)).symm
  simp only [changeSide] at eq
  simp only [← mul_assoc] at eq
  apply (a.tall_unit j).mul_right_cancel
  apply peel eq j
  intro l ne
  rcases lt_or_gt_of_ne ne with lj | jl
  · rw [a.tall_zero j.val l lj, mul_zero, mul_zero]
  · rw [ih l jl]

/-- A level is needed precisely at a strict decrease of the tail annihilator. -/
def Paid (b : Fin n → R) (t : Fin n) : Prop :=
  ∃ x : R, (∀ u, t < u → b u * x = 0) ∧ b t * x ≠ 0

/-- A fork selector may depend on both the output row and the sampled row.
Only omitted tall differences need to descend from the later weights. -/
theorem weighted_prefixes_of (a : Spine A) (d : Spine B) (pick : Fin n → Fin n → Prop)
    (talls : ∀ t : Fin n, b ⬝ᵥ Φ (tall t.val) A = c ⬝ᵥ Φ (tall t.val) B)
    (forks : ∀ t : Fin n, ∀ h ≤ t, pick t h → ∀ i : ℕ, 0 < i → i ≤ h.val →
      b ⬝ᵥ Φ (fork i h.val (t.val-h.val)) A = c ⬝ᵥ Φ (fork i h.val (t.val-h.val)) B)
    (skip : ∀ t : Fin n, ∀ h ≤ t, ¬ pick t h → ∀ i : ℕ, 0 < i → i ≤ h.val →
      (∀ u, t < u → b u * (Φ (tall i) A h - Φ (tall i) B h) = 0) →
      b t * (Φ (tall i) A h - Φ (tall i) B h) = 0) :
    ∀ t, b t = c t ∧ ∀ k ≤ t, ∀ j, b t * A k j = b t * B k j := by
  apply descend
  intro t ih
  have later (u : Fin n) (tu : t < u) :=
    weighted_Φ a.strict d.strict (t := u) (w := b u) (ih u tu).2
  have focus (T : FiniteRootedTree) (eq : b ⬝ᵥ Φ T A = c ⬝ᵥ Φ T B)
      (za : ∀ j < t, Φ T A j = 0) (zb : ∀ j < t, Φ T B j = 0) :
      b t * Φ T A t = c t * Φ T B t := by
    unfold dotProduct at eq
    apply peel eq t
    intro j ne
    rcases lt_or_gt_of_ne ne with jt | tj
    · rw [za j jt, zb j jt, mul_zero, mul_zero]
    · rw [later j tj T j le_rfl, (ih j tj).1]
  have live := focus _ (talls t) (fun j hj => a.tall_zero t.val j hj)
    (fun j hj => d.tall_zero t.val j hj)
  have cols (i : ℕ) (h : Fin n) (ht : h ≤ t) :
      b t * Φ (tall i) A h = b t * Φ (tall i) B h := by
    by_cases zi : i = 0
    · simp only [zi, Φ_tall, pow_zero]
    by_cases high : h.val < i
    · rw [a.tall_zero i h high, d.tall_zero i h high]
    by_cases pay : pick t h
    · have e := focus _ (forks t h ht pay i (by omega) (by omega))
        (fun j hj => a.fork_zero _ _ _ j (by omega))
        (fun j hj => d.fork_zero _ _ _ j (by omega))
      rw [a.fork_front i h t ht, d.fork_front i h t ht, ← mul_assoc, ← mul_assoc, ← live] at e
      apply (a.tall_unit t).mul_right_cancel
      rwa [mul_right_comm (b t) _ (Φ (tall t.val) A t),
        mul_right_comm (b t) (Φ (tall i) B h) (Φ (tall t.val) A t)]
    · rw [← sub_eq_zero, ← mul_sub]
      apply skip t h ht pay i (by omega) (by omega)
      intro u tu
      rw [mul_sub, sub_eq_zero]
      exact later u tu _ h (ht.trans tu.le)
  exact ⟨(d.tall_unit t).mul_right_cancel ((cols t.val t le_rfl).symm.trans live),
    weighted_entries a d cols⟩

theorem weighted_prefixes (a : Spine A) (d : Spine B)
    (talls : ∀ t : Fin n, b ⬝ᵥ Φ (tall t.val) A = c ⬝ᵥ Φ (tall t.val) B)
    (forks : ∀ t : Fin n, Paid b t → ∀ h ≤ t, ∀ i : ℕ, 0 < i → i ≤ h.val →
      b ⬝ᵥ Φ (fork i h.val (t.val-h.val)) A = c ⬝ᵥ Φ (fork i h.val (t.val-h.val)) B) :
    ∀ t, b t = c t ∧ ∀ k ≤ t, ∀ j, b t * A k j = b t * B k j := by
  refine weighted_prefixes_of a d (fun t _ => Paid b t) talls
    (fun t h ht pay => forks t pay h ht) ?_
  intro t h _ pay i _ _ later
  by_contra ne
  exact pay ⟨_, later, ne⟩

/-- Common width reduction for all selectors. The callback recovers weighted
prefixes at equal width, using the original reads via the supplied identity. -/
theorem all_trees_of {m : ℕ} {M : Matrix (Fin m) (Fin m) R} {w : Fin m → R}
    (nm : n ≤ m) (a : Spine M) (d : Spine B)
    (talls : ∀ t : Fin m, w ⬝ᵥ Φ (tall t.val) M = c ⬝ᵥ Φ (tall t.val) B)
    (recover : ∀ A : Matrix (Fin n) (Fin n) R, Spine A →
      (∀ T, (w ∘ Fin.castLE nm) ⬝ᵥ Φ T A = w ⬝ᵥ Φ T M) →
      ∀ t, (w ∘ Fin.castLE nm) t = c t ∧
        ∀ k ≤ t, ∀ j, (w ∘ Fin.castLE nm) t * A k j = (w ∘ Fin.castLE nm) t * B k j) :
    ∀ T, w ⬝ᵥ Φ T M = c ⬝ᵥ Φ T B := by
  have tail : ∀ i : Fin m, n ≤ i.val → w i = 0 := by
    apply descend
    intro i ih hi
    have zero : Φ (tall i.val) B = 0 := funext fun j => d.tall_zero _ j (by omega)
    have e := talls i
    rw [zero, dotProduct_zero, dotProduct,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
    · exact (a.tall_unit i).mul_right_cancel (e.trans (zero_mul _).symm)
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with ji | ij
      · rw [a.tall_zero i.val j ji, mul_zero]
      · rw [ih j ij (by omega), zero_mul]
  have ap : Spine (prefixMatrix M nm) :=
    ⟨prefix_strict_lower a.strict nm,
      fun i j eq => a.edge (Fin.castLE nm i) (Fin.castLE nm j) eq⟩
  have pre (T : FiniteRootedTree) :
      (w ∘ Fin.castLE nm) ⬝ᵥ Φ T (prefixMatrix M nm) = w ⬝ᵥ Φ T M := by
    rw [Φ_prefix a.strict nm, dotProduct, dotProduct]
    exact sum_prefix_zero_tail nm (fun i => w i * Φ T M i)
      (fun i hi => by rw [tail i hi, zero_mul])
  have pairs := recover _ ap pre
  intro T
  rw [← pre, dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  rw [weighted_Φ ap.strict d.strict (pairs t).2 T t le_rfl, (pairs t).1]

/-- Width reduction, the finite test, and transport to all literal rooted weights. -/
theorem all_trees {m : ℕ} {M : Matrix (Fin m) (Fin m) R} {w : Fin m → R}
    (nm : n ≤ m) (a : Spine M) (d : Spine B)
    (talls : ∀ t : Fin m, w ⬝ᵥ Φ (tall t.val) M = c ⬝ᵥ Φ (tall t.val) B)
    (forks : ∀ t : Fin n, Paid (w ∘ Fin.castLE nm) t → ∀ h ≤ t, ∀ i : ℕ,
      0 < i → i ≤ h.val → w ⬝ᵥ Φ (fork i h.val (t.val-h.val)) M =
        c ⬝ᵥ Φ (fork i h.val (t.val-h.val)) B) :
    ∀ T, w ⬝ᵥ Φ T M = c ⬝ᵥ Φ T B := by
  apply all_trees_of nm a d talls
  intro A ap pre
  exact weighted_prefixes ap d (b := w ∘ Fin.castLE nm) (c := c)
    (fun t => (pre _).trans (talls (Fin.castLE nm t)))
    (fun t p h ht i zi ih => (pre _).trans (forks t p h ht i zi ih))

end RKResearch.Certified.UnitSpine
