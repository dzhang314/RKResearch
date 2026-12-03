module

public import RKPaidReverseTwoNodeCausal
public import RKCert.ReviewedNative.WeightedClockBand
public import RKCert.ReviewedNative.NativeClockStaircase
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Homogeneous change of the actual one-node-supported reverse row system, with only the paid small units. -/

namespace RKResearch.Certified.Graded.Reverse.UnitQuadratic.Paid
open RKResearch Polynomial Module RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open RKResearch.Certified.Graded.Reverse.TwoNode
open RKCert.ReverseTwoNode.Paid

open scoped Classical Matrix

noncomputable section
variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
set_option maxRecDepth 3500
set_option maxHeartbeats 800000

/-- A single row system, in either orientation. The actual comparison order
enters through the causal operator and the separate pivot statement. -/
structure ReverseRows (N : (Fin s → K) →ₗ[K] (Fin s → K)) (y v d g : (Fin s → K)) (a : K) : Prop where
  support : ∀ i, y i≠a → d i=0
  base : N v=diag y v
  next : N d=g
  quadratic : ∀i, N (powerWeight y v 1) i=y i^2*v i/2+d i
  cubic : ∃ k : K, ∀i, N (powerWeight y v 2) i=y i^3*v i/3+(2*a/3)*d i+k*g i
  quartic : ∃ k l : K, ∀i, N (powerWeight y v 3) i=y i^4*v i/4+a^2/2*d i+(k+l*y i)*g i
  advance : ∃ k l : K, ∀i, N g i=(k+l*y i)*g i
  shifted : ∃ k l m : K, ∀i, N (diag y g) i=(k+l*y i+m*y i^2)*g i

/-- Homogeneous change of feature for the one-node-supported quadratic jet. -/
theorem reduce_reverse_rows_paid {N : (Fin s → K) →ₗ[K] (Fin s → K)} {y v d g : (Fin s → K)} {a : K}
    (pay : RKCert.ReverseTwoNode.Paid.Units K) (ha : a≠0) (r : ReverseRows N y v d g a) :
    TwoNodeRows N y (powerWeight y v 1+(2/a) • d) (a⁻¹ • g) := by
  let h := powerWeight y v 1+(2/a) • d
  let G := a⁻¹ • g
  have hval (i) : h i=y i*v i+(2/a)*d i := by simp [h,powerWeight]
  have scaled (k:ℕ) : powerWeight y h k=powerWeight y v (k+1)+((2/a)*a^k) • d := by
    ext i
    simp only [powerWeight,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hval]
    by_cases he : y i=a
    · rw [he]; ring
    · rw [r.support i he]; ring
  have dG : diag y G=a⁻¹ • diag y g := by ext i; simp [G]; ring
  obtain ⟨b,eb⟩:=r.cubic
  obtain ⟨q,l,eq⟩:=r.quartic
  obtain ⟨k,e,ek⟩:=r.advance
  obtain ⟨m,f,z,em⟩:=r.shifted
  change TwoNodeRows N y h G
  refine ⟨?_,⟨a*(b+2),?_⟩,⟨a*(q+2*a),a*l,?_⟩,⟨k,e,?_⟩,⟨m,f,z,?_⟩⟩
  · intro i; change N (powerWeight y v 1+(2/a) • d) i=_
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.next,r.quadratic,hval]
    change _= _+2*(a⁻¹*g i)
    by_cases he : y i=a
    · rw [he]; field_simp [ha, pay.two, pay.three, pay.four]
    · rw [r.support i he]; field_simp [ha, pay.two, pay.three, pay.four]; ring
  · intro i
    rw [scaled 1,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.next,eb,hval]
    change _= _+_*(a⁻¹*g i)
    by_cases he : y i=a
    · rw [he]; field_simp [ha, pay.two, pay.three, pay.four]; ring
    · rw [r.support i he]; field_simp [ha, pay.two, pay.three, pay.four]; ring
  · intro i
    rw [scaled 2,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.next,eq,hval]
    change _= _+_*(a⁻¹*g i)
    by_cases he : y i=a
    · rw [he]; field_simp [ha, pay.two, pay.three, pay.four]; ring
    · rw [r.support i he]; field_simp [ha, pay.two, pay.three, pay.four]; ring
  · intro i; simp only [G,map_smul,Pi.smul_apply,smul_eq_mul,ek]; ring
  · intro i; rw [dG,map_smul,Pi.smul_apply,smul_eq_mul,em]
    change _= _*(a⁻¹*g i); ring

end
end RKResearch.Certified.Graded.Reverse.UnitQuadratic.Paid
