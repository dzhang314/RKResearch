module

public import RKCert.ReviewedNative.ACWordComplementaryMoments

import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Reverse
open scoped FiniteRootedTree Matrix BigOperators

/-- A predicate of paid trees, stable under a leaf attachment and a unary root. -/
structure RootWrapClosed (T : FiniteRootedTree → Prop) : Prop where
  clock : ∀ {t}, T t → T (t ◂ leaf)
  primitive : ∀ {t}, T t → T (leaf ◂ t)

/-- Literal cleared order on a specified class of native rooted trees. -/
def HasTreeOrderOn {ι R : Type*} [Fintype ι] [CommSemiring R]
    (T : FiniteRootedTree → Prop) (q : ℕ) (A : Matrix ι ι R) (b : ι → R) : Prop :=
  ∀ t, T t → (t.order : ℕ) ≤ q → ((t.factorial : ℕ) : R) * (b ⬝ᵥ Φ t A) = 1

variable {T : FiniteRootedTree → Prop} {q : ℕ}

theorem HasTreeOrderOn.map {ι R S : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S]
    {A : Matrix ι ι R} {b : ι → R} (ho : HasTreeOrderOn T q A b) (f : R →+* S) :
    HasTreeOrderOn T q (A.map f) (f ∘ b) := by
  intro t ht hp
  simpa only [RingHom.map_mul, map_natCast, RingHom.map_dotProduct,
    map_Φ, RingHom.map_one] using congrArg f (ho t ht hp)

private theorem RootWrapClosed.addBush (hc : RootWrapClosed T)
    {t : FiniteRootedTree} (ht : T t) (k : ℕ) : T (t.addBush k) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact hc.clock ih

section Probe

variable {ι R : Type*} [Fintype ι] [CommSemiring R]
    {A : Matrix ι ι R} {b : ι → R}

private theorem filtered_probe_normTree (hc : RootWrapClosed T) (ho : HasTreeOrderOn T q A b)
    {t : FiniteRootedTree} (ht : T t) (k : ℕ) (pay : k+(t.order : ℕ) ≤ q) :
    ((k+(t.order : ℕ) : ℕ) : R) * probe A b k (normTree A t) = 1 := by
  have budget : ((t.addBush k).order : ℕ) ≤ q := by
    simpa only [order_addBush, Nat.add_comm] using pay
  have raw := ho (t.addBush k) (hc.addBush ht k) budget
  have read : probe A b k (Φ t A) = b ⬝ᵥ Φ (t.addBush k) A := by
    rw [Φ_addBush]
    simp only [probe, row_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply, Pi.pow_apply, nodes]
    ac_rfl
  rw [normTree, map_smul, smul_eq_mul, read, ← mul_assoc]
  simpa only [factorial, PNat.mul_coe, Nat.cast_mul, order_addBush,
    forestFactorial_addBush, Nat.add_comm] using raw

private theorem filtered_forest_isUnit (ho : HasTreeOrderOn T q A b)
    {t : FiniteRootedTree} (ht : T t) (pay : (t.order : ℕ) ≤ q) :
    IsUnit (((t.forestFactorial : ℕ) : R)) := by
  have u := IsUnit.of_mul_eq_one _ (ho t ht pay)
  rw [factorial, PNat.mul_coe, Nat.cast_mul] at u
  exact isUnit_of_mul_isUnit_right u

end Probe

section Field

variable {K : Type*} [Field K] {s h : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b y : Fin s → K} {u : Fin (h+1) → K}

private def wrappedTreeSpace (T : FiniteRootedTree → Prop)
    (A : Matrix (Fin s) (Fin s) K) (j : ℕ) : Submodule K (Fin s → K) :=
  Submodule.span K {x | ∃ t : FiniteRootedTree, T t ∧ (t.order : ℕ) ≤ j+1 ∧ x = Φ t A}

private theorem mem_wrappedTreeSpace {j : ℕ} {t : FiniteRootedTree}
    (ht : T t) (hj : (t.order : ℕ) ≤ j+1) :
    Φ t A ∈ wrappedTreeSpace T A j :=
  Submodule.subset_span ⟨t, ht, hj, rfl⟩

private theorem wrappedTreeSpace_mat (hc : RootWrapClosed T) (A : Matrix (Fin s) (Fin s) K) (j : ℕ) :
    wrappedTreeSpace T A j ≤ (wrappedTreeSpace T A (j+1)).comap (mat A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, htj, rfl⟩
  change mat A (Φ t A) ∈ wrappedTreeSpace T A (j+1)
  rw [show mat A (Φ t A) = Φ (leaf ◂ t) A by simp]
  exact mem_wrappedTreeSpace (hc.primitive ht) (by
    simp only [order, PNat.add_coe, PNat.one_coe]
    omega)

private theorem wrappedTreeSpace_reflection (hc : RootWrapClosed T)
    (A : Matrix (Fin s) (Fin s) K) (j : ℕ) :
    wrappedTreeSpace T A j ≤ (wrappedTreeSpace T A (j+1)).comap (diag (reflectedClock A)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, htj, rfl⟩
  change diag (reflectedClock A) (Φ t A) ∈ wrappedTreeSpace T A (j+1)
  have e : diag (reflectedClock A) (Φ t A) = Φ t A - Φ (t ◂ leaf) A := by
    ext i
    simp only [diag_apply, reflectedClock, Pi.sub_apply, Pi.one_apply, Φ, Pi.mul_apply,
      nodes, sub_mul, one_mul]
    rw [mul_comm ((A *ᵥ 1) i) (Φ t A i)]
  rw [e]
  apply (wrappedTreeSpace T A (j+1)).sub_mem
  · exact mem_wrappedTreeSpace ht (by omega)
  · exact mem_wrappedTreeSpace (hc.clock ht) (by
      simp only [order, PNat.add_coe, PNat.one_coe]
      omega)

private theorem wrapped_seed_annih (hc : RootWrapClosed T) (ho : HasTreeOrderOn T q A b)
    (j k : ℕ) (pay : j+k+2 ≤ q) :
    reflectedStageRow A b k ∈ annih (wrappedTreeSpace T A j) := by
  have cut : wrappedTreeSpace T A j ≤ (row (reflectedStageRow A b k)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, htj, rfl⟩
    have e := reflectedStageRow_normTree_of_probes (A:=A) (b:=b) t k
      (fun m hm => filtered_probe_normTree hc ho ht m (by omega))
      (fun m hm => filtered_probe_normTree hc ho (hc.primitive ht) m (by
        simp only [order, PNat.add_coe, PNat.one_coe]
        omega))
    rw [normTree, map_smul, smul_eq_mul] at e
    change row (reflectedStageRow A b k) (Φ t A) = 0
    apply (filtered_forest_isUnit ho ht (by omega)).mul_left_cancel
    rwa [mul_zero]
  exact mem_annih.mpr (fun v hv => cut hv)

private theorem wrapped_reverse_annih (hc : RootWrapClosed T) (ho : HasTreeOrderOn T q A b)
    (j : ℕ) (pay : j+h+1 ≤ q) :
    reverseWordDefect A b h ≤ annih (wrappedTreeSpace T A j) := by
  cases h with
  | zero => exact bot_le
  | succ n =>
    refine adjointFlag_annih_of_graded_columns (p:=q) (wrappedTreeSpace T A)
      (wrappedTreeSpace_mat hc A) (wrappedTreeSpace_reflection hc A)
      (fun l hl => wrapped_seed_annih hc ho l 0 (by omega)) (monomialCredit A b) ?_ j n (by omega)
    intro l m hm
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact wrapped_seed_annih hc ho l k.val (by have := k.isLt; omega)

/-- Exact direct read of one admitted normalized tree against the same physical
reverse model used by the word cut. The reflected seed pays only actual wraps. -/
theorem HasTreeOrderOn.direct_model_normTree_pair (ho : HasTreeOrderOn T q A b)
    (hc : RootWrapClosed T)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    {t : FiniteRootedTree} (ht : T t) (pay : h+(t.order : ℕ) ≤ q) :
    row y (normTree A t) = ∑ k, u k / ((k.val+(t.order : ℕ) : ℕ) : K) := by
  have pos := t.order.pos
  have mem : normTree A t ∈ wrappedTreeSpace T A ((t.order : ℕ)-1) :=
    (wrappedTreeSpace T A _).smul_mem _ (mem_wrappedTreeSpace ht (by omega))
  have paid : (t.order : ℕ)-1+h+1 ≤ q := by omega
  have ann := wrapped_reverse_annih hc ho ((t.order : ℕ)-1) paid hy
  have z := mem_annih.mp ann (normTree A t) mem
  rw [row_apply, sub_dotProduct, sub_eq_zero] at z
  refine z.trans ?_
  rw [dotProduct_comm, ← row_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul, row_apply, dotProduct_comm, ← row_apply, div_eq_mul_inv]
  apply congrArg (u k * ·)
  exact eq_inv_of_mul_eq_one_right (filtered_probe_normTree hc ho ht k.val
    (by have := k.isLt; omega))

end Field

/-- One root join of word trees, surrounded only by linear word operations. -/
inductive ACWordForkTree : FiniteRootedTree → Prop where
  | join {t v} : ACWordTree t → ACWordTree v → ACWordForkTree (t # v)
  | clock {t} : ACWordForkTree t → ACWordForkTree (t ◂ leaf)
  | primitive {t} : ACWordForkTree t → ACWordForkTree (leaf ◂ t)

theorem ACWordForkTree.of_word {t : FiniteRootedTree} (ht : ACWordTree t) : ACWordForkTree t :=
  .join ht ACWordTree.leaf

theorem acWordFork_wrapClosed : RootWrapClosed ACWordForkTree :=
  ⟨@ACWordForkTree.clock, @ACWordForkTree.primitive⟩

abbrev HasACWordForkOrder {ι R : Type*} [Fintype ι] [CommSemiring R]
    (q : ℕ) (A : Matrix ι ι R) (b : ι → R) := HasTreeOrderOn ACWordForkTree q A b

section Product

variable {K : Type*} [Field K] {s h a l : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b y d x : Fin s → K} {u : Fin (h+1) → K}

private theorem join_order_succ (t v : FiniteRootedTree) :
    ((t # v).order : ℕ) + 1 = (t.order : ℕ) + (v.order : ℕ) := by
  have ht := t.order.pos
  have hv := v.order.pos
  have pos : (1 : ℕ+) < t.order + v.order := by
    change 1 < ((t.order + v.order : ℕ+) : ℕ)
    rw [PNat.add_coe]
    omega
  rw [order_rootedSum, PNat.sub_coe, ite_eq_left pos, PNat.add_coe, PNat.one_coe]
  omega

private theorem join_normTree (A : Matrix (Fin s) (Fin s) K) (t v : FiniteRootedTree) :
    normTree A (t # v) = normTree A t * normTree A v := by
  ext i
  simp only [normTree, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, forestFactorial_rootedSum,
    PNat.mul_coe, Nat.cast_mul, Φ_rootedSum]
  ac_rfl

/-- Only a single fork is needed to pair a word defect times a word column
against the reverse model. The two factors need not have the same grade. -/
theorem HasACWordForkOrder.direct_model_wordDefect_mul_zero (ho : HasACWordForkOrder q A b)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (pay : h+a+l+1 ≤ q) (hd : d ∈ acWordZeroSpace A a) (hx : x ∈ acWordSpace A l) :
    row y (d*x) = 0 := by
  have left : acWordZeroSpace A a ≤ ((row y).comp (diag x)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, t', ht, ht', eq, htj, rfl⟩
    let z := normTree A t - normTree A t'
    have right : acWordSpace A l ≤ ((row y).comp (diag z)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, hvj, rfl⟩
      have vu := filtered_forest_isUnit (T:=ACWordForkTree) ho (ACWordForkTree.of_word hv)
        (by omega : (v.order : ℕ) ≤ q)
      change row y (z * Φ v A) = 0
      apply vu.mul_left_cancel
      rw [mul_zero]
      have scale : (((v.forestFactorial : ℕ) : K) * row y (z * Φ v A)) =
          row y (z * normTree A v) := by
        rw [show normTree A v = ((v.forestFactorial : ℕ) : K) • Φ v A from rfl,
          mul_smul_comm, map_smul, smul_eq_mul]
      rw [scale]
      change row y ((normTree A t - normTree A t') * normTree A v) = 0
      rw [sub_mul, map_sub, sub_eq_zero, ← join_normTree, ← join_normTree]
      have ord := join_order_succ t v
      have ord' := join_order_succ t' v
      have same := congrArg (fun n : ℕ+ => (n : ℕ)) eq
      have joinEq : ((t # v).order : ℕ) = ((t' # v).order : ℕ) := by omega
      rw [HasTreeOrderOn.direct_model_normTree_pair ho acWordFork_wrapClosed hy (.join ht hv)
        (by omega), HasTreeOrderOn.direct_model_normTree_pair ho acWordFork_wrapClosed hy
        (.join ht' hv) (by omega), joinEq]
    have e := LinearMap.mem_ker.mp (right hx)
    change row y (z*x) = 0 at e
    change row y (x*z) = 0
    simpa only [mul_comm x z] using e
  have e := LinearMap.mem_ker.mp (left hd)
  change row y (x*d) = 0 at e
  simpa only [mul_comm x d] using e

end Product
end RKResearch.Certified.Graded
