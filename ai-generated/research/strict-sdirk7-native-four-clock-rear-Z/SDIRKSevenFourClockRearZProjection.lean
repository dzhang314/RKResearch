module
public import SDIRKSevenFourClockRearCuts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def fourRearZF9 (z : K) : K :=
  83*z^9 - 2706*z^8 + 37815*z^7 - 295150*z^6 + 1408305*z^5 -
  4241250*z^4 + 8046325*z^3 - 9267300*z^2 + 5880000*z - 1568000

omit [CharZero K] in
theorem fourRearZ_project_identity (z v : K) :
    fourClockD₃ z*fourClockD z v-
      (fourClockD₃ z*v+fourClockD₂ z+2*fourClockD₃ z)*fourClockDD z v (2-v)=
        80*fourRearZF9 z := by
  unfold fourRearZF9 fourClockD fourClockDD fourClockD₃ fourClockD₂ fourClockD₁ fourClockD₀
    scaledLegendre3 scaledLegendre4
  ring

theorem fourRearZ_degree9_zero {z v : K} (d : fourClockD z v=0)
    (e : fourClockDD z v (2-v)=0) : fourRearZF9 z=0 := by
  have r := fourRearZ_project_identity z v
  rw [d,e,mul_zero,mul_zero,sub_self] at r
  exact (mul_eq_zero.mp r.symm).resolve_left (by norm_num)

theorem actual_four_clock_rear_Z_projection {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (b5 : b 5≠0) (phase : RearZeroPhase γ A b) : fourRearZF9 (γ⁻¹)=0 := by
  obtain ⟨d,h⟩ := actual_four_clock_rear_cuts ho ha hd hγ cap cover
  rcases h with g|l
  · exact (b5 g.1).elim
  rcases l.2 with z|a
  · exact fourRearZ_degree9_zero d z.2
  · exact (a.1.tapLive phase.tapZero).elim

theorem actual_rear_Z_raw_tap {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b5 : b 5≠0) (phase : RearZeroPhase γ A b) : A 6 5=0 := by
  have b6 := (terminal_chronology ho ha hd hγ).2.1
  by_contra raw
  exact (div_ne_zero (mul_ne_zero raw b6) (mul_ne_zero hγ b5)) phase.tapZero

#print axioms fourRearZ_project_identity
#print axioms actual_four_clock_rear_Z_projection
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
