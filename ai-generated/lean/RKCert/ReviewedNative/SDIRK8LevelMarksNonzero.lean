module

public import RKCert.ReviewedNative.SDIRK8LevelCalibration
public import RKCert.ReviewedNative.SDIRK8PhysicalMomentsPairA
public import RKCert.ReviewedNative.SDIRK8PhysicalMomentsPairB

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

/-- The ten interior placements need not share the same multiplier before reduction
modulo `L`. Every corresponding actual marked scalar is nonzero on `L=0`. -/
theorem pair_ne_zero (ho : HasOrder 8 A b) (zL : L g=0) {r t : ℕ}
    (hr : 0<r) (hrt : r<t) (ht : t<6) : row b (Op.eval A (pair g r t) 1) ≠ 0 := by
  intro z
  apply no_common_LP g zL
  have cases : (r=1 ∧ t=2) ∨ (r=1 ∧ t=3) ∨ (r=1 ∧ t=4) ∨ (r=1 ∧ t=5) ∨ (r=2 ∧ t=3) ∨ (r=2 ∧ t=4) ∨ (r=2 ∧ t=5) ∨ (r=3 ∧ t=4) ∨ (r=3 ∧ t=5) ∨ (r=4 ∧ t=5) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := pair12 ho g
    rw [z,zL] at h
    linear_combination (-1/4:K)*h
  · have h := pair13 ho g
    rw [z,zL] at h
    linear_combination (-1/3:K)*h
  · have h := pair14 ho g
    rw [z,zL] at h
    linear_combination (-1/2:K)*h
  · have h := pair15 ho g
    rw [z,zL] at h
    linear_combination (-1/1:K)*h
  · have h := pair23 ho g
    rw [z,zL] at h
    linear_combination (-1/6:K)*h
  · have h := pair24 ho g
    rw [z,zL] at h
    linear_combination (-1/4:K)*h
  · have h := pair25 ho g
    rw [z,zL] at h
    linear_combination (-1/2:K)*h
  · have h := pair34 ho g
    rw [z,zL] at h
    linear_combination (-1/6:K)*h
  · have h := pair35 ho g
    rw [z,zL] at h
    linear_combination (-1/3:K)*h
  · have h := pair45 ho g
    rw [z,zL] at h
    linear_combination (-1/4:K)*h

end RKResearch.Certified.Graded.SDIRKEightDepth
