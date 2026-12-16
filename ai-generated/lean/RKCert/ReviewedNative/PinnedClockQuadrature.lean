module

public import RKCert.ReviewedNative.ParametricNodalMoments
public import RKCert.ReviewedNative.SampleClockGateSelection
public import RKCert.ReviewedNative.PaidNodalQuadrature
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Literal unit weights and the next monomial defect on pinned clocks -/

namespace RKResearch.Certified.PinnedClockQuadrature

open Polynomial RKResearch.Certified.ParametricNodalMoments
  RKResearch.Certified.SampleClockGates RKResearch.Certified.PaidNodalQuadrature
  RKCert.ReviewedNative.UnitBetaSquareMass
open scoped Polynomial

section Quadrature

variable {τ K : Type*} [DecidableEq τ] [Field K]

/-- The cardinal weight is the erased-hull moment times the
nonzero barycentric scalar. -/
theorem cardinal_weight_ne_zero (I : K[X] →ₗ[K] K) (s : Finset τ) (c : τ → K)
    (distinct : Set.InjOn c s) {i : τ} (hi : i ∈ s)
    (paid : I (Lagrange.nodal (s.erase i) c) ≠ 0) :
    I (Lagrange.basis s c i) ≠ 0 := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  exact mul_ne_zero (Lagrange.nodalWeight_ne_zero distinct hi) paid

/-- Once the monic hull has nonzero moment, the first monomial
beyond ordinary interpolation must fail. -/
theorem nodal_next_monomial_ne (I : K[X] →ₗ[K] K) (s : Finset τ) (c : τ → K)
    (nonempty : s.Nonempty) (distinct : Set.InjOn c s)
    (paid : I (Lagrange.nodal s c) ≠ 0) :
    quadr s c I (X^s.card) ≠ I (X^s.card) := by
  let F := Lagrange.nodal s c
  have Fdeg : F.natDegree = s.card := Lagrange.natDegree_nodal
  have monic : F.Monic := Lagrange.nodal_monic
  have Ftop : F.coeff s.card = 1 := by simpa only [Fdeg] using monic.coeff_natDegree
  have degree : (F-X^s.card).natDegree < s.card := by
    have top : (F-X^s.card).coeff s.card = 0 := by rw [coeff_sub,Ftop,coeff_X_pow_self,sub_self]
    have ub : (F-X^s.card).natDegree ≤ s.card := by
      have := natDegree_sub_le F (X^s.card)
      simpa only [Fdeg,natDegree_X_pow,max_self] using this
    by_contra! stop
    have eq := ub.antisymm stop
    have z : F-X^s.card = 0 := leadingCoeff_eq_zero.mp (by rw [← coeff_natDegree,eq]; exact top)
    rw [z,natDegree_zero] at eq
    exact nonempty.card_pos.ne' eq.symm
  have low := exact_below s c I distinct (F-X^s.card) degree
  have gone : quadr s c I F = 0 := by
    simpa only [F,mul_one] using multiple_zero s c I (1 : K[X])
  intro high
  rw [map_sub, map_sub, high, sub_left_inj, gone] at low
  exact paid low.symm

end Quadrature

section Pinned

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

omit [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ] in
private theorem nodal_disjSum {K : Type*} [Field K] (u : κ → K) (x : σ → K)
    (s : Finset κ) (t : Finset σ) :
    Lagrange.nodal (s.disjSum t) (Sum.elim u x) =
      Lagrange.nodal s u * Lagrange.nodal t x := by
  simp only [Lagrange.nodal_eq, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr]

private theorem erase_inl_disjSum (i : κ) :
    (Finset.univ : Finset (κ ⊕ σ)).erase (Sum.inl i) =
      (Finset.univ.erase i).disjSum Finset.univ := by
  ext j
  cases j <;> simp

private theorem erase_inr_disjSum (i : σ) :
    (Finset.univ : Finset (κ ⊕ σ)).erase (Sum.inr i) =
      Finset.univ.disjSum (Finset.univ.erase i) := by
  ext j
  cases j <;> simp

/-- Actual gate inventory: the full hull for the next monomial
and every one-site deletion for the physical cardinal weights. -/
noncomputable def pinnedMomentGates (u : κ → ℚ) :
    Option (κ ⊕ σ) → MvPolynomial σ ℚ
  | none => hullMoment mass (Lagrange.nodal Finset.univ u) Finset.univ
  | some (Sum.inl i) => hullMoment mass (Lagrange.nodal (Finset.univ.erase i) u) Finset.univ
  | some (Sum.inr i) => hullMoment mass (Lagrange.nodal Finset.univ u) (Finset.univ.erase i)

theorem pinnedMomentGates_live (u : κ → ℚ) (capacity : Fintype.card κ < Fintype.card σ)
    (i : Option (κ ⊕ σ)) : pinnedMomentGates u i ≠ 0 := by
  cases i with
  | none =>
    apply mass_hullMoment_ne_zero Lagrange.nodal_ne_zero
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Finset.card_univ]
    exact capacity.le
  | some i =>
    cases i with
    | inl i =>
      apply mass_hullMoment_ne_zero Lagrange.nodal_ne_zero
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Finset.card_univ]
      omega
    | inr i =>
      apply mass_hullMoment_ne_zero Lagrange.nodal_ne_zero
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Finset.card_univ]
      omega

/-- Construct a rational interpolatory quadrature with actual
prescribed pins and enough negative free clocks. Every weight is
nonzero, all lower moments are exact, and the fresh next monomial
fails. No gate nonvanishing, sign assumption on the pins, or matrix
inverse is an input. -/
theorem exists_rational_pinned_quadrature (u : κ → ℚ) (distinct : Function.Injective u)
    (capacity : Fintype.card κ < Fintype.card σ) :
    ∃ (x : σ → ℚ) (w : κ ⊕ σ → ℚ), (∀ i, x i < 0) ∧
      Function.Injective (Sum.elim u x) ∧ (∀ i, w i ≠ 0) ∧
      (∀ j < Fintype.card (κ ⊕ σ),
        (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^j) = 1 / ((j+1 : ℕ) : ℚ)) ∧
      (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^(Fintype.card (κ ⊕ σ))) ≠
        1 / (((Fintype.card (κ ⊕ σ))+1 : ℕ) : ℚ) := by
  obtain ⟨_,x,grid,injective,exclude,gates⟩ :=
    exists_negative_rational_grid_avoiding (pinnedMomentGates u)
      (pinnedMomentGates_live u capacity) (Finset.univ.image u)
  let c : κ ⊕ σ → ℚ := Sum.elim u x
  let s : Finset (κ ⊕ σ) := Finset.univ
  let w : κ ⊕ σ → ℚ := fun i => mass (Lagrange.basis s c i)
  have separate (i : κ) (j : σ) : x j ≠ u i := by
    intro eq
    exact exclude j (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)
  have inj : Function.Injective c := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (distinct eq)
    · exact False.elim (separate i j eq.symm)
    · exact False.elim (separate j i eq)
    · exact congrArg Sum.inr (injective eq)
  have hull : mass (Lagrange.nodal s c) ≠ 0 := by
    rw [show s = Finset.univ.disjSum Finset.univ from rfl, nodal_disjSum]
    exact fun z => gates none ((hullMoment_eval _ _ _ _).trans z)
  have deletion (i : κ ⊕ σ) : mass (Lagrange.nodal (s.erase i) c) ≠ 0 := by
    cases i with
    | inl i =>
      rw [show s = Finset.univ from rfl, erase_inl_disjSum, nodal_disjSum]
      exact fun z => gates (some (Sum.inl i)) ((hullMoment_eval _ _ _ _).trans z)
    | inr i =>
      rw [show s = Finset.univ from rfl, erase_inr_disjSum, nodal_disjSum]
      exact fun z => gates (some (Sum.inr i)) ((hullMoment_eval _ _ _ _).trans z)
  have quadRead (j : ℕ) : quadr s c mass (X^j) = ∑ i : κ ⊕ σ, w i * c i ^ j := by
    rw [quadr_apply]
    simp only [eval_pow, eval_X]
    rfl
  have nonempty : s.Nonempty := by
    have h : 0 < s.card := by
      rw [show s=Finset.univ from rfl, Finset.card_univ, Fintype.card_sum]
      omega
    exact Finset.card_pos.mp h
  have massRead (j : ℕ) : mass (X^j : ℚ[X]) = 1 / ((j+1 : ℕ) : ℚ) := by
    rw [mass_X_pow, Nat.cast_add, Nat.cast_one, one_div]
  refine ⟨x,w,fun i => negative_of_mem_grid (grid i),inj,?_,?_,?_⟩
  · intro i
    exact cardinal_weight_ne_zero mass s c inj.injOn (Finset.mem_univ i) (deletion i)
  · intro j hj
    change (∑ i : κ ⊕ σ, w i * c i^j) = _
    rw [← quadRead, exact_below s c mass inj.injOn (X^j), massRead]
    simpa only [natDegree_X_pow, s, Finset.card_univ] using hj
  · change (∑ i : κ ⊕ σ, w i * c i^(Fintype.card (κ ⊕ σ))) ≠ _
    have defect := nodal_next_monomial_ne mass s c nonempty inj.injOn hull
    simpa only [quadRead, massRead, s, Finset.card_univ] using defect

end Pinned
end RKResearch.Certified.PinnedClockQuadrature
