module

public import RKCert.ReviewedNative.ACWordMidpointMoments
public import RKCert.ReviewedNative.ACWordReverseRank

import RKCert.ReviewedNative.DIRKOrderSix
import Lean.Elab.Tactic.Omega

public section

/-! # Uniform DIRK stage lower bound from A,C word order alone -/
namespace RKResearch.Certified.Graded

open RKResearch Module Reverse
open scoped Matrix

/-- A clock window through degree q and the word defects through grade j
lie in the raw word space at j. No order or span equality is needed. -/
theorem acWordMidpoint_le_wordSpace {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) {q j : ℕ} (grade : q ≤ j) :
    (coeffEval A q).range ⊔ acWordZeroSpace A j ≤ acWordSpace A j := by
  have clock (k : ℕ) : normTree A (clockTree k) ∈ acWordSpace A k := by
    induction k with
    | zero =>
      simpa [normTree_clockTree] using Φ_mem_acWordSpace A (j:=0) ACWordTree.leaf (by decide)
    | succ k ih =>
      have e : diag (nodes A) (normTree A (clockTree k)) = normTree A (clockTree (k+1)) := by
        ext i
        simp only [normTree_clockTree, diag_apply, pow_succ']
      have mem := diag_acWordSpace A k ih
      change diag (nodes A) (normTree A (clockTree k)) ∈ acWordSpace A (k+1) at mem
      rwa [e] at mem
  refine sup_le ?_ ?_
  · rintro _ ⟨a,rfl⟩
    rw [coeffEval_apply]
    apply (acWordSpace A j).sum_mem
    intro i _
    exact (acWordSpace A j).smul_mem _
      (acWordSpace_mono A (by have := i.isLt; omega) (clock i.val))
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,u,ht,hu,he,hj,rfl⟩
    exact (acWordSpace A j).sub_mem
      ((acWordSpace A j).smul_mem _ (Φ_mem_acWordSpace A ht hj))
      ((acWordSpace A j).smul_mem _ (Φ_mem_acWordSpace A hu (by rw [←he]; exact hj)))

/-- The physical middle, before choosing any rate of rank growth.
A missing origin or terminal test is paid from the corresponding initial
rank. Only the odd cut (r=1) uses the terminal test. -/
theorem HasACWordOrder.physical_rank_budget {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) {q n e r : ℕ} (gap : e ≤ 1)
    (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hq : 2 ≤ q) (pay : q+n+2 ≤ p) (bit : r ≤ 1) (mid : 2*q+r ≤ p) :
    q+1+r + finrank K (acWordZeroSpace A q) + finrank K (primitiveBack A b n) ≤
      s + finrank K (acWordZeroSpace A (1-e+1)) + finrank K (primitiveBack A b (r-e)) := by
  have ha : A.IsLowerTriangular := by
    intro i j lt
    exact tri i j (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))
  have count (l : ℕ) (le : l ≤ q)
      (sep : ∀ a, coeffEval A l a ∈ acWordZeroSpace A q → a = 0) :
      l+1 + finrank K (acWordZeroSpace A q) + finrank K (primitiveBack A b n) ≤ s ∧
      (∀ t, coordinate (K:=K) t ∉ (coeffEval A l).range ⊔ acWordZeroSpace A q →
        primitiveBack A b n ≤ tailZero t →
        l+2 + finrank K (acWordZeroSpace A q) + finrank K (primitiveBack A b n) ≤ s) := by
    let H := (coeffEval A l).range ⊔ acWordZeroSpace A q
    have dimH : finrank K H = l+1+finrank K (acWordZeroSpace A q) :=
      finrank_range_sup_eq_of_separation _ _ sep
    have cut : primitiveBack A b n ≤ annih H :=
      (primitiveBack_acWord_annih h q n pay).trans
        (annih_antitone (acWordMidpoint_le_wordSpace A le))
    have cap := finrank_annih H
    rw [Fintype.card_fin] at cap
    constructor
    · have := Submodule.finrank_mono cut
      omega
    · intro t outside tail
      have markedCut : primitiveBack A b n ≤ zeroAt (annih H) t :=
        fun _ hv => mem_zeroAt.mpr ⟨cut hv, mem_tailZero.mp (tail hv) t le_rfl⟩
      have room := Submodule.finrank_mono markedCut
      have marked := finrank_zeroAt_annih H t outside
      omega
  obtain ⟨t,L⟩ := exists_lastActive_of_quadrature (A:=A) h.hasQuadratureOrder (by omega)
  cases s with
  | zero => exact Fin.elim0 t
  | succ m =>
    by_cases hr : ∀ i, A 0 i = 0
    · obtain ⟨basic,marked⟩ := count q le_rfl (coeff_separated_acWord_zero_row h hr
        (by omega) (by omega))
      by_cases z : r = 0 ∨ 0 < finrank K (primitiveBack A b (r-e))
      · omega
      have odd : 2*q+1 ≤ p := by omega
      have terminal : nodes A t = 1 ∧ primitiveBack A b n ≤ tailZero t := by
        by_cases he : e = 0
        · have zr : finrank K (primitiveBack A b 1) = 0 := by
            rw [show r-e = 1 by omega] at z
            omega
          obtain ⟨h₀,h₁⟩ := dirk_primitiveBack_one_zero zr
          exact ⟨(sub_eq_zero.mp (L.dirk_reflected_zero ha h₀ h₁)).symm,
            L.dirk_primitiveBack_tail ha h₀ h₁ n⟩
        · have strict : ∀ i j, i ≤ j → A i j = 0 := fun i j le => tri i j (by omega)
          have zr : finrank K (primitiveBack A b 0) = 0 := by
            rw [show r-e = 0 by omega] at z
            omega
          have first : firstSeed A b = 0 := by
            by_contra nz
            have : finrank K (primitiveBack A b 0) = 1 := first_dim_one nz
            omega
          exact ⟨L.node_eq_one strict first, L.primitiveBack_tail strict first n⟩
      have := marked t (endpoint_coordinate_out_acWord_zero_row h odd hr L.live terminal.1) terminal.2
      omega
    · have he : e = 0 := by
        by_contra ne
        exact hr (fun i => tri 0 i (by rw [Fin.val_zero]; omega))
      subst e
      simp only [Nat.sub_zero, Nat.reduceAdd]
      have pos : 0 < finrank K (acWordZeroSpace A 2) := by
        by_contra! z
        have seed := monomialStageDefect_mem_acWordZeroSpace A 1
        have bot : acWordZeroSpace A 2 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        change monomialStageDefect A 1 ∈ acWordZeroSpace A 2 at seed
        rw [bot,Submodule.mem_bot] at seed
        exact hr (dirk_first_row_of_zero_quadratic ha (congrFun seed 0))
      by_cases odd : r = 1
      · have := (count q le_rfl (coeff_separated_acWord_paid h (by omega) (by omega))).1
        omega
      · have := (count (q-1) (by omega) (coeff_separated_acWord_paid h (by omega) (by omega))).1
        omega

private theorem dirk_acWord_two_ended_count {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder p A b)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (pay : q+n+2 ≤ p) (mid : 2*q+1 ≤ p) :
    2*q+n-1 ≤ s := by
  have count := h.physical_rank_budget (e:=0) (r:=1) (by decide)
    (fun _ _ lt => ha lt) hq pay (by decide) mid
  simp only [Nat.sub_zero, Nat.reduceAdd] at count
  have front := dirk_acWord_forward_rank ha h hq (by omega)
  have grow := dirk_acWord_primitiveBack_rank_gain ha h hn (by omega)
  omega

/-- The uniform DIRK lower bound needs only the linear word conditions. -/
theorem HasACWordOrder.dirk_uniform_stages_field {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 5 ≤ p) :
    p+(p-1)/2-3 ≤ s := by
  have count := dirk_acWord_two_ended_count ha h
    (q:=(p-1)/2) (n:=p-(p-1)/2-2) (by omega) (by omega) (by omega) (by omega)
  omega

/-- The denominator-cleared word equations survive a coefficient map. -/
theorem HasACWordOrder.map {ι R S : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S]
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ}
    (h : HasACWordOrder p A b) (f : R →+* S) :
    HasACWordOrder p (A.map f) (f ∘ b) := by
  intro t ht hp
  simpa only [RingHom.map_mul, map_natCast, RingHom.map_dotProduct,
    map_Φ, RingHom.map_one] using congrArg f (h t ht hp)

/-- Uniform DIRK word-order floor over a nontrivial commutative ring,
by taking one maximal residue field before counting any ranks. -/
theorem HasACWordOrder.dirk_uniform_stages {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 5 ≤ p) :
    p+(p-1)/2-3 ≤ s := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact (h.map f).dirk_uniform_stages_field (ha.map f) hp

end RKResearch.Certified.Graded
