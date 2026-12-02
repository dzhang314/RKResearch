module

public import RKReverseTwoNodePrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Merge just the low four localized adjoint equations -/
namespace RKResearch.Certified.Graded.Reverse.TwoNode

open RKResearch.Certified.Graded
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {N : (Fin s→K) →ₗ[K] (Fin s→K)} {y v d g : Fin s→K} {a : K}

structure LocalizedLowRows (N : (Fin s→K) →ₗ[K] (Fin s→K))
    (y v d g : Fin s→K) (a : K) : Prop where
  support : ∀ i,y i≠a → d i=0
  next : N d=g
  quadratic : ∀ i,N (powerWeight y v 1) i=y i^2*v i/2+d i
  cubic : ∃ k : K,∀ i,N (powerWeight y v 2) i=y i^3*v i/3+(2*a/3)*d i+k*g i
  quartic : ∃ k l : K,∀ i,N (powerWeight y v 3) i=y i^4*v i/4+a^2/2*d i+(k+l*y i)*g i
  advance : ∃ k l : K,∀ i,N g i=(k+l*y i)*g i

def mergedHead (y v d : Fin s→K) (a : K) : Fin s→K :=
  powerWeight y v 1+(2/a) • d

theorem mergedHead_apply (y v d : Fin s→K) (a : K) (i : Fin s) :
    mergedHead y v d a i=y i*v i+(2/a)*d i := by simp [mergedHead,powerWeight]

/-- The first four paid small-rank comparisons give the four merged
rows; neither a base ordinary adjoint nor a shifted transpose read
is needed once these normalized low comparisons have been earned. -/
theorem four_low_rows_from_localized (ha : a≠0) (r : LocalizedLowRows N y v d g a) :
    FourLowRows N y (mergedHead y v d a) (a⁻¹ • g) := by
  let h := mergedHead y v d a
  let G := a⁻¹ • g
  have hval (i : Fin s) : h i=y i*v i+(2/a)*d i :=
    mergedHead_apply y v d a i
  have scaled (k : ℕ) : powerWeight y h k=
      powerWeight y v (k+1)+((2/a)*a^k) • d := by
    ext i
    simp only [powerWeight,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hval]
    by_cases e : y i=a
    · rw [e]; ring
    · rw [r.support i e]; ring
  obtain ⟨b,eb⟩ := r.cubic
  obtain ⟨q,l,eq⟩ := r.quartic
  obtain ⟨k,e,ek⟩ := r.advance
  change FourLowRows N y h G
  refine ⟨?_,⟨a*(b+2),?_⟩,⟨a*(q+2*a),a*l,?_⟩,⟨k,e,?_⟩⟩
  · intro i
    change N (powerWeight y v 1+(2/a) • d) i=_
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.next,r.quadratic,hval]
    change _=_+2*(a⁻¹*g i)
    by_cases hA : y i=a
    · rw [hA]; field_simp
    · rw [r.support i hA]; field_simp; ring
  · intro i
    rw [scaled 1,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.next,eb,hval]
    change _=_+_*(a⁻¹*g i)
    by_cases hA : y i=a
    · rw [hA]; field_simp; ring
    · rw [r.support i hA]; field_simp; ring
  · intro i
    rw [scaled 2,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.next,eq,hval]
    change _=_+_*(a⁻¹*g i)
    by_cases hA : y i=a
    · rw [hA]; field_simp; ring
    · rw [r.support i hA]; field_simp; ring
  · intro i
    simp only [G,map_smul,Pi.smul_apply,smul_eq_mul,ek]
    ring

#print axioms four_low_rows_from_localized
end RKResearch.Certified.Graded.Reverse.TwoNode
end
