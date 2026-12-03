module

public import RKCert.ReviewedNative.SDIRK8MissingHeadWeightedBlock
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The measured quadratic on the complete weighted four-site block
is a fixed affine function of the site number, times the genuine seed.
Its nonvanishing uses only the two allowed diagonal ratios and the
already proved nonzero four seed entries. -/
namespace RKResearch.Certified.Graded.DelayedRatio
open CausalFour
variable {I K : Type*} [Field K]
variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def Factor (g t : K) (j : ℕ) := g^2+(j:K)*t*(2*g-t)
def FourNonzero (v : I→K) (i₀ i₁ i₂ i₃ : I) := v i₀≠0 ∧ v i₁≠0 ∧ v i₂≠0 ∧ v i₃≠0

theorem four_defect_reads (P : Window M i₀ i₁ i₂ i₃) {h z : I→K} (g t : K)
    (s0 : h i₀=0) (s1 : h i₁=t) (s2 : h i₂=2*t) (s3 : h i₃=3*t)
    (seed : M z=h*z) (B : Balanced P z t) :
    rawDefect M h z g i₀=Factor g t 0*z i₀ ∧ rawDefect M h z g i₁=Factor g t 1*z i₁ ∧
    rawDefect M h z g i₂=Factor g t 2*z i₂ ∧ rawDefect M h z g i₃=Factor g t 3*z i₃ := by
  obtain ⟨_,_,e21,_,e31,e32⟩:=B
  have y1 : M (M z) i₁=0:=by rw [P.one,P.zero,mul_zero]
  have y2 : M (M z) i₂=t^2*z i₂:=by
    rw [seed,P.two]
    simp only [Pi.mul_apply,s0,s1,zero_mul,mul_zero,zero_add]
    linear_combination t*e21
  have y3 : M (M z) i₃=3*t^2*z i₃:=by
    rw [seed,P.three]
    simp only [Pi.mul_apply,s0,s1,s2,zero_mul,mul_zero,zero_add]
    linear_combination t*e31+2*t*e32
  simp only [rawDefect,Factor,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    P.zero,y1,y2,y3,s0,s1,s2,s3,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem factor_live [CharZero K] {g t : K} (ng : g≠0) (ratio : t=g ∨ t=2*g) (j : ℕ) :
    Factor g t j≠0 := by
  rcases ratio with r|r
  · rw [r]
    have eq : Factor g g j=((j+1:ℕ):K)*g^2:=by rw [Nat.cast_add_one];unfold Factor;ring
    rw [eq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)) (pow_ne_zero _ ng)
  · rw [r]
    have eq : Factor g (2*g) j=g^2:=by unfold Factor;ring
    exact eq.trans_ne (pow_ne_zero 2 ng)

theorem four_defects_live [CharZero K] (P : Window M i₀ i₁ i₂ i₃) {h z : I→K} {g t : K}
    (ng : g≠0) (ratio : t=g ∨ t=2*g) (v0 : z i₀≠0)
    (a10 : P.a10≠0) (a21 : P.a21≠0) (a32 : P.a32≠0)
    (s0 : h i₀=0) (s1 : h i₁=t) (s2 : h i₂=2*t) (s3 : h i₃=3*t)
    (seed : M z=h*z) (B : Balanced P z t) : FourNonzero (rawDefect M h z g) i₀ i₁ i₂ i₃ := by
  obtain ⟨r0,r1,r2,r3⟩:=four_defect_reads P g t s0 s1 s2 s3 seed B
  obtain ⟨v1,v2,v3⟩:=balanced_live P B v0 a10 a21 a32
  exact ⟨r0.trans_ne (mul_ne_zero (factor_live ng ratio 0) v0),r1.trans_ne (mul_ne_zero (factor_live ng ratio 1) v1),
    r2.trans_ne (mul_ne_zero (factor_live ng ratio 2) v2),r3.trans_ne (mul_ne_zero (factor_live ng ratio 3) v3)⟩

end RKResearch.Certified.Graded.DelayedRatio
