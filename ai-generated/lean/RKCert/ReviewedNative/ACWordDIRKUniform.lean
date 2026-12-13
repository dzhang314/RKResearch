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

private theorem dirk_acWord_two_ended_count {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder p A b)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (pay : q+n+2 ≤ p) (mid : 2*q+1 ≤ p) :
    2*q+n-1 ≤ s := by
  let H := (coeffEval A q).range ⊔ acWordZeroSpace A q
  have dimH : finrank K H = q+1+finrank K (acWordZeroSpace A q) :=
    finrank_range_sup_eq_of_separation _ _
      (coeff_separated_acWord_paid h (q:=q) (j:=q) mid (by omega))
  have front := dirk_acWord_forward_rank ha h hq (by omega)
  have grow := dirk_acWord_primitiveBack_rank_gain ha h hn (by omega)
  have cut : primitiveBack A b n ≤ annih H :=
    (primitiveBack_acWord_annih h q n pay).trans
      (annih_antitone (acWordMidpoint_le_wordSpace A (q:=q) le_rfl))
  have cap := finrank_annih H
  rw [Fintype.card_fin] at cap
  have rear := Submodule.finrank_mono cut
  by_cases d₀ : finrank K (acWordZeroSpace A 2) = 0
  · by_cases r₀ : finrank K (primitiveBack A b 1) = 0
    · have seed := monomialStageDefect_mem_acWordZeroSpace A 1
      have bot : acWordZeroSpace A 2 = ⊥ := Submodule.finrank_eq_zero.mp d₀
      change monomialStageDefect A 1 ∈ acWordZeroSpace A 2 at seed
      rw [bot,Submodule.mem_bot] at seed
      obtain ⟨h₀,h₁⟩ := dirk_primitiveBack_one_zero r₀
      obtain ⟨t,L⟩ := exists_lastActive_of_quadrature (A:=A) h.hasQuadratureOrder (by omega)
      cases s with
      | zero => exact Fin.elim0 t
      | succ m =>
        have hr := dirk_first_row_of_zero_quadratic ha
          (show monomialStageDefect A 1 0 = 0 from congrFun seed 0)
        have atOne := (sub_eq_zero.mp (L.dirk_reflected_zero ha h₀ h₁)).symm
        have outside : coordinate (K:=K) t ∉ H :=
          endpoint_coordinate_out_acWord_zero_row h mid hr L.live atOne
        have markedCut : primitiveBack A b n ≤ zeroAt (annih H) t := by
          intro v hv
          exact mem_zeroAt.mpr ⟨cut hv,
            mem_tailZero.mp (L.dirk_primitiveBack_tail ha h₀ h₁ n hv) t le_rfl⟩
        have room := Submodule.finrank_mono markedCut
        have marked := finrank_zeroAt_annih H t outside
        omega
    · omega
  · omega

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
