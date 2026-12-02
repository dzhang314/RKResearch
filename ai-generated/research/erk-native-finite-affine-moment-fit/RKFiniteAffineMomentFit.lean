module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact two-node matching of an arbitrary finite weighted affine room -/
namespace RKResearch.Certified.Graded
open scoped BigOperators

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The weighted bilinear pairing of affine profiles depends exactly on
the first three raw moments; repeated or zero-mass sites are allowed. -/
theorem finite_affine_weighted_pairing_expansion (b z : ι → K)
    (f₀ f₁ g₀ g₁ : K) :
    (∑ i,b i*(f₀+z i*f₁)*(g₀+z i*g₁)) =
      (∑ i,b i)*(f₀*g₀)+(∑ i,b i*z i)*(f₁*g₀+f₀*g₁)+
        (∑ i,b i*(z i)^2)*(f₁*g₁) := by
  classical
  calc
    _ = ∑ i, (b i*(f₀*g₀)+(b i*z i)*(f₁*g₀+f₀*g₁)+(b i*(z i)^2)*(f₁*g₁)) := by
      refine Finset.sum_congr rfl (fun i _=>?_)
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]

omit [Fintype ι] in
/-- Every three scalar moments with nonzero first and second moments
have a true two-node fit supported at the chosen zero and a second
nonzero phase. This statement is purely scalar and field-general. -/
theorem affine_moments_two_nodes
    (m₀ m₁ m₂ : K) (h₁ : m₁≠0) (h₂ : m₂≠0) :
    let μ := m₂/m₁
    let q₁ := m₁/μ
    let q₀ := m₀-q₁
    μ≠0 ∧ q₁≠0 ∧ q₀+q₁=m₀ ∧ q₁*μ=m₁ ∧ q₁*μ^2=m₂ := by
  let μ := m₂/m₁
  let q₁ := m₁/μ
  let q₀ := m₀-q₁
  have mne : μ≠0 := div_ne_zero h₂ h₁
  have one : q₁*μ=m₁ := div_mul_cancel₀ _ mne
  have two : q₁*μ^2=m₂ := by
    calc
      q₁*μ^2=(q₁*μ)*μ := by ring
      _=m₁*(m₂/m₁) := by rw [one]
      _=m₂ := by rw [mul_comm,div_mul_cancel₀ _ h₁]
  exact ⟨mne,div_ne_zero h₁ mne,sub_add_cancel _ _,one,two⟩

/-- An exact signed two-node fit of the full pairing on any finite
original affine block, not merely one triple or one defect expression. -/
theorem finite_affine_weighted_pairing_two_nodes (b z : ι → K)
    (h₁ : (∑ i,b i*z i)≠0) (h₂ : (∑ i,b i*(z i)^2)≠0)
    (f₀ f₁ g₀ g₁ : K) :
    let m₀ := ∑ i,b i
    let m₁ := ∑ i,b i*z i
    let m₂ := ∑ i,b i*(z i)^2
    let μ := m₂/m₁
    let q₁ := m₁/μ
    let q₀ := m₀-q₁
    (∑ i,b i*(f₀+z i*f₁)*(g₀+z i*g₁)) =
      q₀*f₀*g₀+q₁*(f₀+μ*f₁)*(g₀+μ*g₁) := by
  let m₀ := ∑ i,b i
  let m₁ := ∑ i,b i*z i
  let m₂ := ∑ i,b i*(z i)^2
  let μ := m₂/m₁
  let q₁ := m₁/μ
  let q₀ := m₀-q₁
  obtain ⟨_,_,mass,one,two⟩ := affine_moments_two_nodes m₀ m₁ m₂ h₁ h₂
  change q₀+q₁=m₀ at mass
  change q₁*μ=m₁ at one
  change q₁*μ^2=m₂ at two
  change _=q₀*f₀*g₀+q₁*(f₀+μ*f₁)*(g₀+μ*g₁)
  rw [finite_affine_weighted_pairing_expansion]
  change m₀*(f₀*g₀)+m₁*(f₁*g₀+f₀*g₁)+m₂*(f₁*g₁)=_
  rw [←mass,←one,←two]
  ring

omit [Fintype ι] in
/-- Explicit fallback center when the old second moment is zero.
If the zeroth moment is nonzero, use 3*m₁/m₀; otherwise the center
1 suffices. Only 2 and 3 must be nonzero in the field. -/
theorem affine_shift_center_second_zero (m₀ m₁ : K)
    (h₁ : m₁≠0) (two : (2:K)≠0) (three : (3:K)≠0) :
    ∃ ν : K, m₁-ν*m₀≠0 ∧ -(2*ν*m₁)+ν^2*m₀≠0 := by
  by_cases hz : m₀=0
  · refine ⟨1,?_ ,?_⟩
    · simpa [hz]
    · simpa [hz] using neg_ne_zero.mpr (mul_ne_zero two h₁)
  · let ν := 3*m₁/m₀
    have product : ν*m₀=3*m₁ := div_mul_cancel₀ _ hz
    have centeredOne : m₁-ν*m₀= -(2*m₁) := by rw [product]; ring
    have centeredTwo : -(2*ν*m₁)+ν^2*m₀=ν*m₁ := by
      calc
        _ = -(2*ν*m₁)+ν*(ν*m₀) := by ring
        _ = _ := by rw [product]; ring
    have nonzero : ν≠0 := div_ne_zero (mul_ne_zero three h₁) hz
    refine ⟨ν,?_,?_⟩
    · rw [centeredOne]
      exact neg_ne_zero.mpr (mul_ne_zero two h₁)
    · rw [centeredTwo]
      exact mul_ne_zero nonzero h₁

#print axioms finite_affine_weighted_pairing_expansion
#print axioms affine_moments_two_nodes
#print axioms finite_affine_weighted_pairing_two_nodes
#print axioms affine_shift_center_second_zero

end RKResearch.Certified.Graded
