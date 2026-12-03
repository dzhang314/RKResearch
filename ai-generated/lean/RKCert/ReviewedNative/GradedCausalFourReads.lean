module

public import RKCert.ReviewedNative.GradedCoordinatePivots
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal first four rows of a strict causal operator. Arbitrary
strictly earlier taps are present, including zero and skipped taps. -/
namespace RKResearch.Certified.Graded.CausalFour
variable {I K : Type*} [Field K]

structure Window (M : (I→K)→ₗ[K](I→K)) (i₀ i₁ i₂ i₃ : I) where
  a10 : K
  a20 : K
  a21 : K
  a30 : K
  a31 : K
  a32 : K
  zero : ∀ w,M w i₀=0
  one : ∀ w,M w i₁=a10*w i₀
  two : ∀ w,M w i₂=a20*w i₀+a21*w i₁
  three : ∀ w,M w i₃=a30*w i₀+a31*w i₁+a32*w i₂

variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def Window.scale (P : Window M i₀ i₁ i₂ i₃) (k : K) : Window (k • M) i₀ i₁ i₂ i₃ where
  a10:=k*P.a10
  a20:=k*P.a20
  a21:=k*P.a21
  a30:=k*P.a30
  a31:=k*P.a31
  a32:=k*P.a32
  zero w:=by change k*M w i₀=0;rw [P.zero,mul_zero]
  one w:=by change k*M w i₁=_;rw [P.one];ring
  two w:=by change k*M w i₂=_;rw [P.two];ring
  three w:=by change k*M w i₃=_;rw [P.three];ring

def discrepancy (M : (I→K)→ₗ[K](I→K)) (h z : I→K) : I→K :=
  (2:K) • M (h*M (M z))-M (M (h*M z))-h*M (M (M z))

theorem three_discrepancy (P : Window M i₀ i₁ i₂ i₃) (h z : I→K) :
    discrepancy M h z i₀=0 ∧ discrepancy M h z i₁=0 ∧ discrepancy M h z i₂=0 ∧
      discrepancy M h z i₃=(2*h i₂-h i₁-h i₃)*(P.a32*P.a21*P.a10*z i₀) := by
  simp only [discrepancy,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,P.zero,P.one,P.two,P.three]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end RKResearch.Certified.Graded.CausalFour
