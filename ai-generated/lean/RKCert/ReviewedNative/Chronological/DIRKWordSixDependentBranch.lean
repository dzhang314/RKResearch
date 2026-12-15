module

public import RKCert.ReviewedNative.Chronological.DIRKWordSixExit
public import RKCert.ReviewedNative.Chronological.DIRKWordSixMinor
public import RKCert.ReviewedNative.Chronological.DIRKDependentAffineSix

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Module RKResearch
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Consecutive zero head reads make the clock advance exact. Once
two columns have the same first nonzero row at a nonzero clock,
their adjacent primitive equations cannot use the same diagonal. -/
private theorem paid_six_zero_runs (r B : Fin 6 → Fin 6 → K) (x : Fin 6 → K)
    (ind : LinearIndependent K r) (lower : ∀ i j, i < j → B i j = 0)
    (link : ∀ j : Fin 5, r 0 j.castSucc = 0 → r 0 j.succ = 0 →
      ∀ i, r i j.succ = x i*r i j.castSucc)
    (paid : ∀ j : Fin 6, r 0 j = 0 → ∀ i,
      ((j.val+2 : ℕ) : K)*(∑ l, B i l*r l j) = x i*r i j)
    (zeroHead : x 0 = 0 → ∀ i ≠ 0, x i ≠ 0) :
    (∀ j : Fin 4, ¬
      (r 0 j.castSucc.castSucc = 0 ∧ r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
    (x 0 = 0 → ∀ j : Fin 5, ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) := by
  classical
  have lead (j : Fin 6) : ∃ i, r i j ≠ 0 ∧ ∀ k < i, r k j = 0 := by
    let hits := Finset.univ.filter (fun i => r i j ≠ 0)
    have nonempty : hits.Nonempty := by
      by_contra all
      let read : (Fin 6 → K) →ₗ[K] K := LinearMap.proj j
      have span : Submodule.span K (Set.range r) = ⊤ :=
        ind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,Module.finrank_fin_fun])
      have zero : Submodule.span K (Set.range r) ≤ read.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change r i j = 0
        by_contra nz
        exact all ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
      have kill := zero (show (Pi.single j (1 : K) : Fin 6 → K) ∈ Submodule.span K (Set.range r) from
        span.symm ▸ Submodule.mem_top)
      exact one_ne_zero (by simpa only [read,LinearMap.mem_ker,LinearMap.proj_apply,Pi.single_eq_same] using kill)
    have hm : hits.min' nonempty ∈ hits := Finset.min'_mem hits nonempty
    change hits.min' nonempty ∈ Finset.univ.filter (fun i => r i j ≠ 0) at hm
    refine ⟨hits.min' nonempty,(Finset.mem_filter.mp hm).2,?_⟩
    intro k hk
    by_contra nz
    exact (not_le_of_gt hk) (Finset.min'_le hits k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩))
  have diag (j i : Fin 6) (before : ∀ k < i, r k j = 0) :
      (∑ l, B i l*r l j) = B i i*r i j := by
    rw [Finset.sum_eq_single i]
    · intro l _ ln
      rcases lt_or_gt_of_ne ln with lt | gt
      · rw [before l lt,mul_zero]
      · rw [lower i l gt,zero_mul]
    · simp
  have conflict (j : Fin 5) (z₀ : r 0 j.castSucc = 0) (z₁ : r 0 j.succ = 0)
      (i : Fin 6) (live : r i j.castSucc ≠ 0) (before : ∀ k < i, r k j.castSucc = 0)
      (nz : x i ≠ 0) : False := by
    have linked := link j z₀ z₁
    have nextLive : r i j.succ ≠ 0 := linked i ▸ mul_ne_zero nz live
    have nextPrefix (k) (hk : k < i) : r k j.succ = 0 := by rw [linked,before k hk,mul_zero]
    let n : K := ((j.val+2 : ℕ) : K)
    have old : n*B i i = x i := by
      apply mul_right_cancel₀ live
      have e := paid j.castSucc z₀ i
      rw [diag _ _ before,←mul_assoc] at e
      exact e
    have grow : ((j.succ.val+2 : ℕ) : K) = n+1 := by
      simp only [Fin.val_succ,n,Nat.cast_add,Nat.cast_one]
      ring
    have next : (n+1)*B i i = x i := by
      apply mul_right_cancel₀ nextLive
      have e := paid j.succ z₁ i
      rwa [diag _ _ nextPrefix,←mul_assoc,grow] at e
    exact nz (by linear_combination n*next-(n+1)*old)
  constructor
  · intro j ⟨z₀,z₁,z₂⟩
    obtain ⟨i,hi,before⟩ := lead j.succ.castSucc
    have e : r i j.succ.castSucc = x i*r i j.castSucc.castSucc := link j.castSucc z₀ z₁ i
    exact conflict j.succ z₁ z₂ i hi before (fun q => hi (by rw [e,q,zero_mul]))
  · intro h j ⟨z₀,z₁⟩
    obtain ⟨i,hi,before⟩ := lead j.castSucc
    have ne : i ≠ 0 := fun eq => hi (eq.symm ▸ z₀)
    exact conflict j z₀ z₁ i hi before (zeroHead h i ne)


/-- For a paid singular minor the actual common exit cannot have
dependent affine factors. The proof also supplies both causal zero
exclusions for this same scan. -/
theorem forward_word_six_dependent_affine_excluded_of_singular_minor {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ho : HasACWordOrder p A b) (hp : 7 ≤ p)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    let U := acWordZeroSpace A 6
    let f (j : Fin 7) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) (fun j => f j.castSucc) ((normalize U).comp (mat A)),
      let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
      let r (i j : Fin 6) := P j.castSucc i
      let x (i : Fin 6) := nodes A (C.label i)
      let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
      (Matrix.of fun j : Fin 4 =>
        ![r 0 j.succ.castSucc-x 0*r 0 j.castSucc.castSucc,
          r 0 j.succ.castSucc/((j.val+2 : ℕ) : K),
          r 0 j.succ.succ/((j.val+3 : ℕ) : K),
          r 0 j.succ.succ/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 →
      ∃ u : Fin 6 → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i*r i j+u i*(P j.succ 0-x 0*r 0 j)) ∧
        (∀ i j, n j*((∑ l, C.B i l*r l j)-u i*C.B 0 0*r 0 j) =
          x i*r i j-x 0*u i*r 0 j) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ j : Fin 4, ¬ (r 0 j.castSucc.castSucc = 0 ∧
          r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
        (x 0 = 0 → ∀ j : Fin 5, ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) ∧
        (x 1*(C.B 1 0-u 1*C.B 0 0)+x 0*u 1*C.B 1 1 = 0 → False) := by
  dsimp only
  intro C singular
  let r (i j : Fin 6) := normalize (acWordZeroSpace A 6)
    (nodes A ^ (j.val+1)) (C.label i)
  let x (i : Fin 6) := nodes A (C.label i)
  let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
  let P (i : Fin 6) (j : Fin 7) := normalize (acWordZeroSpace A 6)
    (nodes A ^ (j.val+1)) (C.label i)
  obtain ⟨u,w,a,u0,clock,_,center,guard⟩ := forward_word_six_common_exit ho hp cap C
  have clockHead (j : Fin 6) : w j = P 0 j.succ-x 0*r 0 j := by
    have eq : P 0 j.succ = x 0*r 0 j+u 0*w j := clock 0 j
    rw [u0,one_mul] at eq
    linear_combination -eq
  have advance (i j : Fin 6) :
      P i j.succ = x i*r i j+u i*(P 0 j.succ-x 0*r 0 j) := by
    rw [←clockHead]
    exact clock i j
  have next (j : Fin 5) (a : r 0 j.castSucc = 0) (b : r 0 j.succ = 0) (i : Fin 6) :
      r i j.succ = x i*r i j.castSucc := by
    have eq : r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc) :=
      advance i j.castSucc
    simpa only [a,b,mul_zero,sub_zero,add_zero] using eq
  have paid (j : Fin 6) (z : r 0 j = 0) (i : Fin 6) :
      n j*(∑ l, C.B i l*r l j) = x i*r i j := by
    have eq : n j*((∑ l, C.B i l*r l j)-u i*C.B 0 0*r 0 j) =
        x i*r i j-x 0*u i*r 0 j := center i j
    simpa only [z,mul_zero,sub_zero] using eq
  have zeroHead (h : x 0 = 0) (i : Fin 6) (hi : i ≠ 0) : x i ≠ 0 := by
    intro q
    have nonzero : x 0*u i ≠ 0 := guard i hi q
    exact nonzero (by rw [h,zero_mul])
  obtain ⟨noThree,noPair⟩ := paid_six_zero_runs r C.B x C.independent C.weak next paid zeroHead
  refine ⟨u,u0,advance,center,guard,noThree,noPair,?_⟩
  intro dependent
  let e := C.B 1 0-u 1*C.B 0 0
  have taps (j : Fin 6) : (∑ l, C.B 1 l*r l j) = C.B 1 0*r 0 j+C.B 1 1*r 1 j := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have z : (∑ l : Fin 4, C.B 1 l.succ.succ*r l.succ.succ j) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      have lt : (1 : Fin 6) < l.succ.succ := by
        change 1 < (l.val+1)+1
        omega
      rw [C.weak _ _ lt,zero_mul]
    rw [z,add_zero]
    rfl
  have affine (j : Fin 6) :
      (x 1-n j*C.B 1 1)*r 1 j = (x 0*u 1+n j*e)*r 0 j := by
    have hh : n j*((∑ l, C.B 1 l*r l j)-u 1*C.B 0 0*r 0 j) =
        x 1*r 1 j-x 0*u 1*r 0 j := center 1 j
    rw [taps] at hh
    dsimp only [e]
    linear_combination -hh
  have clock₂ (j : Fin 5) :
      r 1 j.succ = x 1*r 1 j.castSucc+u 1*(r 0 j.succ-x 0*r 0 j.castSucc) :=
    advance 1 j.castSucc
  have independent : LinearIndependent K (Fin.cases (r 0) (fun _ : Fin 1 => r 1)) := by
    let keep (j : Fin 2) : Fin 6 := ⟨j.val,by have := j.isLt; omega⟩
    have inj : Function.Injective keep := fun i j z => Fin.ext (congrArg (fun k : Fin 6 => k.val) z)
    have eq : r ∘ keep = Fin.cases (r 0) (fun _ : Fin 1 => r 1) := by
      funext j
      fin_cases j <;> rfl
    exact eq ▸ C.independent.comp keep inj
  have units (j : ℕ) (pos : 0 < j) (pay : j ≤ p) : (j : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos pay).ne_zero
  exact dependent_affine_six_impossible units hp (r 0) (r 1) independent (x 0) (u 1)
    (x 1) (C.B 1 1) e dependent (guard 1 (by decide)) noThree noPair affine clock₂
    singular
/-- The two dimension caps and the same native six-column scan
exclude the dependent affine factors. The surviving witness keeps
its centered and clock recurrences, not just its nonzero coupling. -/
theorem forward_word_six_dependent_affine_excluded {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 7 ≤ p)
    (small : finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 4) + 3)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    let U := acWordZeroSpace A 6
    let f (j : Fin 7) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) (fun j => f j.castSucc) ((normalize U).comp (mat A)),
      let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
      let r (i j : Fin 6) := P j.castSucc i
      let x (i : Fin 6) := nodes A (C.label i)
      let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
      ∃ u : Fin 6 → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i*r i j+u i*(P j.succ 0-x 0*r 0 j)) ∧
        (∀ i j, n j*((∑ l, C.B i l*r l j)-u i*C.B 0 0*r 0 j) =
          x i*r i j-x 0*u i*r 0 j) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ j : Fin 4, ¬ (r 0 j.castSucc.castSucc = 0 ∧
          r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
        (x 0 = 0 → ∀ j : Fin 5, ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) ∧
        (x 1*(C.B 1 0-u 1*C.B 0 0)+x 0*u 1*C.B 1 1 = 0 → False) := fun C =>
  forward_word_six_dependent_affine_excluded_of_singular_minor ho hp cap C
    (forward_word_six_greedy_minor_of_dim_cap ha ho (by omega) small C)

end RKResearch.Certified.Graded.Chronological
