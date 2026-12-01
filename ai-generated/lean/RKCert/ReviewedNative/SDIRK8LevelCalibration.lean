module

public import RKCert.ReviewedNative.SDIRK8SixLevelSingleton
public import RKCert.ReviewedNative.SDIRK8PhysicalUnits
public import RKCert.ReviewedNative.SDIRK8PhysicalMomentsSingle

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

/-- A single mark at any of the seven affordable ordinal positions. -/
theorem single_paid_scalar (ho : HasOrder 8 A b) (r : ℕ) (hr : r≤6) :
    241920*row b (Op.eval A (single g r) 1) = 8*asix g r*M g+(6-2*(r:K))*L g := by
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa using single0 ho g
  · simpa using single1 ho g
  · simpa using single2 ho g
  · simpa using single3 ho g
  · simpa using single4 ho g
  · simpa using single5 ho g
  · simpa using single6 ho g

namespace LevelCover
variable (D : LevelCover A b g)

include D in
theorem L_zero (ho : HasOrder 8 A b) : L g=0 := by
  have a := tall7 ho g
  rw [D.tall7_zero, mul_zero] at a
  exact a.symm

theorem scalar_of_constant (ho : HasOrder 8 A b) {r : ℕ} (hr : r≤6) (c : K)
    (hc : ∀ i, D.active i → D.level i=r → nodes A i=c) : 6*c=asix g r := by
  have h := single_paid_scalar (g:=g) ho r hr
  rw [D.single_eq r hr c hc,D.L_zero ho] at h
  have m := tall6 ho g
  have q : (6*c-asix g r)*M g=0 := by
    linear_combination (1/8:K)*h-6*c*m
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (no_common_LM _ (D.L_zero ho)))

theorem level_occupied (ho : HasOrder 8 A b) (r : ℕ) (hr : r≤6) :
    ∃ i, D.active i ∧ D.level i=r := by
  by_contra e
  have h0 := D.scalar_of_constant ho hr 0 (fun i hi hh => (e ⟨i,hi,hh⟩).elim)
  have h1 := D.scalar_of_constant ho hr 1 (fun i hi hh => (e ⟨i,hi,hh⟩).elim)
  rw [←h0] at h1
  norm_num at h1

end LevelCover
end RKResearch.Certified.Graded.SDIRKEightDepth
