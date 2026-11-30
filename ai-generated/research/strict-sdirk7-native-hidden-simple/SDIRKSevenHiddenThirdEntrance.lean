module
public import SDIRKSevenVisibleGhostSplit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Physically cubic-pure, with no assumption that the coordinate is live. -/
def CubicPureAt (A : Matrix (Fin 8) (Fin 8) K) (i : Fin 8) : Prop :=
  ∀ w∈zeroSpace A 3, w i=0

/-- One actual cubic-pure third row already forces front A, nonzero
neighbor seed, and the irreducible scalar head cubic. In the Kappa-zero
split, the literal strict advance, not the seed, supplies the exclusion. -/
theorem actual_hidden_third_arithmetic
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (p : CubicPureAt A 2) : FrontArithmeticPhase γ A ∧
      arithmeticKappa (frontFirstGap γ A)≠0 ∧ pureThirdPolynomial (frontFirstGap γ A)=0 := by
  let g := SDIRKSix.seed A
  let u := frontFirstGap γ A
  let r := frontNearTap γ A
  have rd := actual_front_local_reads ho ha hd hγ
  have g2 : g 2=0 := p g (zeroSpace_mono A (by decide : 2≤3) (SDIRKSix.seed_zero A))
  have ng := p (SDIRKSix.tapMap A γ g) (SDIRKSeven.tap_seed_zero ho)
  change mat A g 2-γ*g 2=0 at ng
  rw [front_head₂ ha hd] at ng
  have p20 : A 2 0*g 0+A 2 1*g 1=0 := by linear_combination ng
  have g0 : g 0≠0 := by
    change SDIRKSix.seed A 0≠0
    rw [SDIRKSeven.seed₀ ha hd]
    exact pow_ne_zero 2 hγ
  have onlyA : FrontArithmeticPhase γ A := by
    apply (actual_front_phase ho ha hd hγ).resolve_left
    intro hz
    have a21 := rd.nearTap
    rw [hz.tapZero,mul_zero] at a21
    have a20 := rd.outerTap
    rw [hz.tapZero,sub_zero,hz.third] at a20
    have anz : A 2 0≠0 := by
      rw [a20]
      exact mul_ne_zero hγ (sub_ne_zero.mpr (Ne.symm hz.first_ne_two))
    rw [a21,zero_mul,add_zero] at p20
    exact mul_ne_zero anz g0 p20
  have k : arithmeticKappa u≠0 := by
    intro hz
    have v1 := rd.seed1
    change seed γ⁻¹ A 1=arithmeticKappa u at v1
    rw [seed_scale,hz] at v1
    change (γ⁻¹)^2*g 1=0 at v1
    have g1 := (mul_eq_zero.mp v1).resolve_left (pow_ne_zero 2 (inv_ne_zero hγ))
    rw [g1,mul_zero,add_zero] at p20
    have a20 := (mul_eq_zero.mp p20).resolve_right g0
    have h := rd.outerTap
    rw [a20,onlyA.third] at h
    have ru : r=2*u := (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hγ)).symm
    have d : arithmeticD u=4*u := by
      unfold arithmeticKappa at hz
      unfold arithmeticD
      linear_combination (u-2)*hz
    have t := onlyA.read.tapLaw
    change arithmeticD u*r=2*u*(3*u-2) at t
    rw [d,ru] at t
    have f : u*(u+2)=0 := by linear_combination (1/2:K)*t
    have q := (mul_eq_zero.mp f).resolve_left rd.first_ne
    have b : u=-(2:K) := by linear_combination q
    rw [b] at hz
    norm_num [arithmeticKappa] at hz
  exact ⟨onlyA,k,actual_pure_third_contact_of_A ho ha hd hγ onlyA.tapLive k g2⟩

#print axioms actual_hidden_third_arithmetic
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
