module
public import RKCert.ReviewedNative.GradedColumns
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The complete visible-top comparison at budgets four and five

The hypotheses isolate equations (2), (4), and (5) of the paid
commutator argument. Their four/five-budget algebra does not assume
clock separation or division by the penultimate read.
-/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
noncomputable section
variable {K : Type*} [Field K]

/-- Three paid commutator readings at `R=3`. The first two are
one-clock readings; the last is the two-clock reading. -/
structure PaidR3Cut (δ r₂ r₃ a u w M : K) : Prop where
  oneLast : δ * (r₃*w) = 0
  oneBefore : δ * (r₂*u) = 0
  two : δ * (r₂*(M*(u+w)-a*u*w)+r₃*w^2) = 0
  paidUnit : M ≠ 0
  notTwoEndpoint : ¬ (u = 0 ∧ w = 0)

theorem PaidR3Cut.reciprocal_zero_of_gap {δ r₂ r₃ a u w M : K}
    (h : PaidR3Cut δ r₂ r₃ a u w M) (gap : δ ≠ 0) : r₂ = 0 := by
  have w3 := (mul_eq_zero.mp h.oneLast).resolve_left gap
  have u2 := (mul_eq_zero.mp h.oneBefore).resolve_left gap
  have htwo := (mul_eq_zero.mp h.two).resolve_left gap
  by_contra nh
  have uz : u = 0 := (mul_eq_zero.mp u2).resolve_left nh
  have wz : w = 0 := by
    have w3sq : r₃*w^2 = 0 := by rw [pow_two, ← mul_assoc, w3, zero_mul]
    rw [uz, zero_add, mul_zero, zero_mul, sub_zero, w3sq, add_zero] at htwo
    exact (mul_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left nh)).resolve_left h.paidUnit
  exact h.notTwoEndpoint ⟨uz,wz⟩

/-- At budget four the two distinct initial clocks force the last three
moments geometric. In the equal-clock case the adjacent physical
coordinate comparison instead gives `M T = y₀ P`. -/
theorem budgetFour_visible_read {T P Q y₀ y₁ a r₂ r₃ u w M M₄ : K}
    (_top : T ≠ 0) (a_def : P = a*T) (r_def : Q = (a^2-r₂)*T)
    (h : PaidR3Cut (y₀-y₁) r₂ r₃ a u w M)
    (adj : y₀ = y₁ → M₄*T = y₀*P) :
    (y₀ ≠ y₁ → P^2 = Q*T) ∧ (y₀ = y₁ → M₄*T = y₀*P) := by
  refine ⟨?_,adj⟩
  intro sep
  have z := h.reciprocal_zero_of_gap (sub_ne_zero.mpr sep)
  rw [a_def,r_def,z,sub_zero]
  ring

/-- At budget five the two `R=3` cuts use `(i,k)=(1,1),(2,0)`.
A nonzero reciprocal would make both initial gaps zero, inconsistent
with the two adjacent paid coefficients which differ by one. -/
theorem budgetFive_reciprocal_two_zero {y₀ y₁ y₂ y₃ y₄ y₅ a r₂ r₃ M₁ M₂ m : K}
    (h₀ : PaidR3Cut (y₀-y₁) r₂ r₃ a y₃ y₄ M₁)
    (h₁ : PaidR3Cut (y₁-y₂) r₂ r₃ a y₄ y₅ M₂)
    (adj₀ : y₀=y₁ → m+5=y₀*a) (adj₁ : y₁=y₂ → m+4=y₁*a) : r₂=0 := by
  by_contra nz
  have e₀ : y₀=y₁ := by
    by_contra h
    exact nz (h₀.reciprocal_zero_of_gap (sub_ne_zero.mpr h))
  have e₁ : y₁=y₂ := by
    by_contra h
    exact nz (h₁.reciprocal_zero_of_gap (sub_ne_zero.mpr h))
  have t₀ := adj₀ e₀
  have t₁ := adj₁ e₁
  rw [e₀] at t₀
  have contradiction : (1:K)=0 := by linear_combination t₀-t₁
  exact one_ne_zero contradiction

/-- Full next-degree proportionality, including the top-kernel vectors.
This is a linear argument, not a claim about a polynomial tested only
on visible vectors. In the unequal branch the two translates `u±v`
return the missing kernel case, without needing a finite-field count. -/
theorem lateFour_wedge [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    (T P Q : V →ₗ[K] K) (u : V) (hu : T u ≠ 0)
    (y₀ y₁ M : K) (liveM : M ≠ 0)
    (adj : y₀=y₁ → ∀ v, T v ≠ 0 → M*T v = y₀*P v)
    (unequal : y₀≠y₁ → ∀ v, T v ≠ 0 → (P v)^2 = Q v*T v) :
    ∀ v, P v*T u=P u*T v := by
  have ker : ∀ v, T v=0 → P v=0 := by
    intro v hv
    have addLive : T (u+v)≠0 := by simpa only [map_add,hv,add_zero] using hu
    by_cases eq : y₀=y₁
    · have py : y₀ ≠ 0 := by
        intro yz
        have a := adj eq u hu
        rw [yz,zero_mul] at a
        exact (mul_ne_zero liveM hu) a
      have a := adj eq u hu
      have b := adj eq (u+v) addLive
      rw [map_add,hv,add_zero,map_add] at b
      have z : y₀*P v=0 := by linear_combination a - b
      exact (mul_eq_zero.mp z).resolve_left py
    · have subLive : T (u-v)≠0 := by simpa only [map_sub,hv,sub_zero] using hu
      have a := unequal eq u hu
      have b := unequal eq (u+v) addLive
      have c := unequal eq (u-v) subLive
      rw [map_add,map_add,map_add,hv,add_zero] at b
      rw [map_sub,map_sub,map_sub,hv,sub_zero] at c
      have z : (2:K)*(P v)^2=0 := by linear_combination b+c-2*a
      have q2 : (P v)^2=0 := (mul_eq_zero.mp z).resolve_left (by norm_num)
      rw [pow_two] at q2
      exact (mul_eq_zero.mp q2).elim id id
  intro v
  have h : T ((T u) • v - (T v) • u) = 0 := by
    simp only [map_sub,map_smul,smul_eq_mul]
    ring
  have q := ker _ h
  simp only [map_sub,map_smul,smul_eq_mul] at q
  linear_combination q

/-- The final visible-top threshold cancellation. Here `u=A v` and
`w=(Y-y₀)v` are the two genuine next-degree late vectors. The form `T`
is the next top tap and `P` its penultimate. -/
theorem budgetFive_visible_penultimate_zero {V : Type*} [AddCommGroup V] [Module K V]
    (T P : V →ₗ[K] K) (u w : V) (t a y₀ m : K) (ht : t≠0)
    (topU : T u=t) (penU : P u=a*t)
    (topW : T w=(m+5)*t-y₀*(a*t))
    (penW : P w=(m+4)*(a*t)-y₀*(a^2*t))
    (ratio : P w*T u=P u*T w) : a*t=0 := by
  rw [topU,penU,topW,penW] at ratio
  have e : (a*t)*t=0 := by linear_combination -ratio
  exact (mul_eq_zero.mp e).resolve_right ht

end
end RKResearch.Certified.Graded.ERK11BudgetFive
