module

public import RKCert.ReviewedNative.Chronological.RationalScalarRowContinuation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

/-! # Continue the adjusted polynomial line through the causal bank -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

variable {K I β : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype β]

/-- The independent first affine pair's shifted factor can be
made monic without changing the right transfer or the row. -/
theorem rational_affine_pair_scalar_monic
    (G : Matrix β β (RatFunc K)) (f : β → RatFunc K) (α δ Δ : K) (α₀ : α≠0) :
    let τ := algebraMap K[X] (RatFunc K)
    let x : RatFunc K := RatFunc.X
    let N := RatFunc.C α*x-RatFunc.C δ
    parameterShift (1:K) N • rationalRowShift G f=(x*RatFunc.C Δ) • f →
    τ (X+C (1-δ/α)) • rationalRowShift G f=(x*RatFunc.C (Δ/α)) • f := by
  intro τ x N raw
  have cα : RatFunc.C α≠0 :=
    fun e => α₀ (RatFunc.C_injective (e.trans (map_zero _).symm))
  have fact : parameterShift (1:K) N=RatFunc.C α*τ (X+C (1-δ/α)) := by
    change parameterShift (1:K) (RatFunc.C α*RatFunc.X-RatFunc.C δ)=_
    rw [map_sub,map_mul,parameterShift_X]
    rw [show parameterShift (1:K) (RatFunc.C α)=RatFunc.C α from
      (parameterShift (1:K)).commutes α,
      show parameterShift (1:K) (RatFunc.C δ)=RatFunc.C δ from (parameterShift (1:K)).commutes δ]
    change RatFunc.C α*(RatFunc.X+RatFunc.C (1:K))-RatFunc.C δ=
      RatFunc.C α*(algebraMap K[X] (RatFunc K)) (X+C (1-δ/α))
    simp only [map_add,RatFunc.algebraMap_C,map_sub,map_one,mul_add,mul_sub,mul_one]
    have eq : α*(δ/α)=δ := by field_simp [α₀]
    rw [← map_mul,eq,show (algebraMap K[X] (RatFunc K)) X=RatFunc.X from rfl]
    ring
  rw [fact,← smul_smul] at raw
  have eq : RatFunc.C α • ((x*RatFunc.C (Δ/α)) • f)=(x*RatFunc.C Δ) • f := by
    rw [smul_smul,← mul_assoc,mul_comm (RatFunc.C α) x,mul_assoc,← map_mul]
    rw [show α*(Δ/α)=Δ by field_simp [α₀]]
  apply (smul_right_injective _ cα)
  exact raw.trans eq.symm

variable [DecidableEq β]

/-- Exact chronological propagation from an affine error line.
Every adjusted row is a polynomial multiple of the same rational
row. A causal matrix suffices: no spectral, degree, or sampling
hypothesis is imposed on the later physical rows. -/
theorem causal_rational_polynomial_profile
    (ord : I → ℕ) (separate : Function.Injective ord)
    (B : Matrix I I K) (tri : ∀ i j, ord i<ord j → B i j=0)
    (y δ γ : I → K) (Z : Matrix I β (RatFunc K))
    (G : Matrix β β (RatFunc K)) (unit : IsUnit G)
    (f : β → RatFunc K) (f₀ : f≠0) (s : K[X]) (μ ε : K) (μ₀ : μ≠0) :
    let τ := algebraMap K[X] (RatFunc K)
    let x : RatFunc K := RatFunc.X
    let l := τ s • f
    τ (X+C ε) • rationalRowShift G f=(x*RatFunc.C μ) • f →
    (∀ i, rationalRowShift G (Z i)=y i • Z i+δ i • l ∧
      rationalRowShift G (Z i)=x • ((∑ k, B i k • Z k)+γ i • l)) →
    ∃ p : I → K[X], ∀ i, Z i=τ (p i) • f := by
  classical
  intro τ x l scalar eqs
  have hC (a : K) : τ (C a)=RatFunc.C a := RatFunc.algebraMap_C _
  have hX : τ (X : K[X])=x := rfl
  let S := rationalRowShift G
  have groundSmul (a : K) (v : β → RatFunc K) :
      a • v=RatFunc.C a • v := by
    funext j
    exact RatFunc.smul_eq_C_mul a (v j)
  have each (n : ℕ) : ∀ i, ord i=n → ∃ p : K[X], Z i=τ p • f := by
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro i hi
    let r (k : I) : K[X] := if h : ord k<ord i then Classical.choose (ih (ord k) (hi ▸ h) k rfl) else 0
    let A := ∑ k ∈ Finset.univ.erase i, C (B i k)*r k
    let Q := A+C (γ i)*s
    have rl (k : I) (hk : ord k<ord i) : Z k=τ (r k) • f := by
      dsimp only [r]
      rw [dite_eq_left hk]
      exact Classical.choose_spec (ih (ord k) (hi ▸ hk) k rfl)
    have earlier : (∑ k ∈ Finset.univ.erase i, B i k • Z k)=τ A • f := by
      change _ = τ (∑ k ∈ Finset.univ.erase i, C (B i k)*r k) • f
      rw [map_sum,Finset.sum_smul]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have ne : ord k≠ord i := fun eq => (Finset.mem_erase.mp hk).1 (separate eq)
      rcases lt_or_gt_of_ne ne with lt | gt
      · rw [rl k lt,groundSmul,map_mul,hC,smul_smul]
      · rw [show B i k=0 from tri i k gt,zero_smul,map_zero,zero_mul,map_zero,zero_smul]
    have read : (∑ k, B i k • Z k)+γ i • l=B i i • Z i+τ Q • f := by
      have split := Finset.sum_erase_add (s := Finset.univ) (f := fun k => B i k • Z k) (Finset.mem_univ i)
      rw [← split,earlier,show Q=A+C (γ i)*s from rfl,map_add,map_mul,hC,add_smul,
        show l=τ s • f from rfl,groundSmul (γ i),smul_smul]
      abel
    have shifted : S (Z i)=x • (B i i • Z i+τ Q • f) := by
      have h := (eqs i).2
      change S (Z i)=x • ((∑ k, B i k • Z k)+γ i • l) at h
      rwa [read] at h
    have prism : τ (C (y i)-C (B i i)*X) • Z i=τ (X*Q-C (δ i)*s) • f := by
      have e := (eqs i).1.symm.trans shifted
      funext j
      have eu := congrFun e j
      change y i • Z i j+δ i • (τ s*f j)=x*(B i i • Z i j+τ Q*f j) at eu
      simp only [RatFunc.smul_eq_C_mul] at eu
      change τ (C (y i)-C (B i i)*X)*Z i j=τ (X*Q-C (δ i)*s)*f j
      rw [map_sub,map_sub,map_mul,map_mul,map_mul,hC,hC,hC,hX]
      calc
        _ = (RatFunc.C (y i)*Z i j+RatFunc.C (δ i)*(τ s*f j))-
            x*(RatFunc.C (B i i)*Z i j)-RatFunc.C (δ i)*(τ s*f j) := by ring
        _ = _ := by rw [eu]; ring
    exact rational_scalar_row_continuation G unit f (Z i) f₀ s Q (y i) (B i i) (δ i) μ ε μ₀
      scalar prism shifted
  exact ⟨fun i => Classical.choose (each (ord i) i rfl),fun i => Classical.choose_spec (each (ord i) i rfl)⟩

end RKResearch.Certified.Graded.Chronological
