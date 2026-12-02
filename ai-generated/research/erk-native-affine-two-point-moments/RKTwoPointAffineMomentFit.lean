module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Exact two-point replacement for the quadratic moment of an affine triple -/
namespace RKResearch.Certified.Graded

variable {K : Type*} [Field K]

/-- Replace moments at parameters 0,1,theta by parameters 0,mu
while keeping the original affine baseline. Two nonzero centered
moments are exactly the existence criterion for this representation
with a nonzero second node and nonzero mass. -/
theorem affine_three_to_two_moment_certificate
    (a d p theta : K) (h1 : d+p*theta≠0) (h2 : d+p*theta^2≠0) :
    let m0 := a+d+p
    let m1 := d+p*theta
    let m2 := d+p*theta^2
    let mu := m2/m1
    let q1 := m1/mu
    let q0 := m0-q1
    mu≠0 ∧ q1≠0 ∧ q0+q1=m0 ∧ q1*mu=m1 ∧ q1*mu^2=m2 := by
  let m0 := a+d+p
  let m1 := d+p*theta
  let m2 := d+p*theta^2
  let mu := m2/m1
  let q1 := m1/mu
  let q0 := m0-q1
  have hn : mu≠0 := div_ne_zero h2 h1
  have one : q1*mu=m1 := div_mul_cancel₀ _ hn
  have two : q1*mu^2=m2 := by
    calc
      q1*mu^2 = (q1*mu)*mu := by ring
      _ = m1*(m2/m1) := by rw [one]
      _ = m2 := by rw [mul_comm,div_mul_cancel₀ _ h1]
  exact ⟨hn,div_ne_zero h1 hn,sub_add_cancel _ _,one,two⟩

/-- The weighted bilinear pairing on all affine functions is preserved,
not just the value on a chosen quadratic defect. This is the scalar
certificate used by the signed rank-one triangular RK change. -/
theorem affine_three_to_two_weighted_pairing
    (a d p theta : K) (h1 : d+p*theta≠0) (h2 : d+p*theta^2≠0)
    (f₀ f₁ g₀ g₁ : K) :
    let m0 := a+d+p
    let m1 := d+p*theta
    let m2 := d+p*theta^2
    let mu := m2/m1
    let q1 := m1/mu
    let q0 := m0-q1
    a*f₀*g₀ + d*(f₀+f₁)*(g₀+g₁) + p*(f₀+theta*f₁)*(g₀+theta*g₁) =
      q0*f₀*g₀ + q1*(f₀+mu*f₁)*(g₀+mu*g₁) := by
  let m0 := a+d+p
  let m1 := d+p*theta
  let m2 := d+p*theta^2
  let mu := m2/m1
  let q1 := m1/mu
  let q0 := m0-q1
  obtain ⟨_,_,mass,one,two⟩ := affine_three_to_two_moment_certificate a d p theta h1 h2
  change a*f₀*g₀ + d*(f₀+f₁)*(g₀+g₁) + p*(f₀+theta*f₁)*(g₀+theta*g₁) =
    q0*f₀*g₀ + q1*(f₀+mu*f₁)*(g₀+mu*g₁)
  change q0+q1=m0 at mass
  change q1*mu=m1 at one
  change q1*mu^2=m2 at two
  symm
  calc
    _ = (q0+q1)*f₀*g₀+(q1*mu)*(f₁*g₀+f₀*g₁)+(q1*mu^2)*f₁*g₁ := by ring
    _ = _ := by rw [mass,one,two]; dsimp [m0,m1,m2]; ring

/-- With three genuinely distinct affine parameters and nonzero late
mass, the two moment exceptions are disjoint. -/
theorem affine_moment_exceptions_disjoint {d p theta : K} (pn : p≠0)
    (t0 : theta≠0) (t1 : theta≠1) (first : d+p*theta=0) :
    d+p*theta^2≠0 := by
  intro second
  have k : p*theta*(theta-1)=0 := by linear_combination second-first
  exact (mul_ne_zero (mul_ne_zero pn t0) (sub_ne_zero.mpr t1)) k

#print axioms affine_three_to_two_moment_certificate
#print axioms affine_three_to_two_weighted_pairing
#print axioms affine_moment_exceptions_disjoint

end RKResearch.Certified.Graded
