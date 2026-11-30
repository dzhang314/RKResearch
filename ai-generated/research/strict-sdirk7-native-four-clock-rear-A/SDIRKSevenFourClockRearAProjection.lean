module
public import SDIRKSevenFourClockLeader
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def fourRearARead0 (z : K) : K :=
  49*fourClockD₃ z*fourClockD₀ z-4*fourClockD₂ z*fourClockD₁ z
def fourRearARead1 (z : K) : K :=
  42*fourClockD₃ z*fourClockD₁ z-12*(fourClockD₂ z)^2

def fourRearAF16 (z : K) : K :=
  157*z^16 - 6908*z^15 + 121473*z^14 - 1071250*z^13 + 4652525*z^12 -
  4427460*z^11 - 53652155*z^10 + 293727100*z^9 - 714050775*z^8 +
  798495250*z^7 + 251625325*z^6 - 2261007000*z^5 + 3634691375*z^4 -
  3184326250*z^3 + 1655403750*z^2 - 480200000*z+60025000

theorem fourRearA_linear_read {z v : K} (lead : fourClockD₃ z≠0)
    (d : fourClockD z v=0) (e : fourClockDD z v (2*v)=0) :
    fourRearARead0 z+v*fourRearARead1 z=0 := by
  have c : fourClockD₃ z*(4*fourClockD₂ z*v^2+6*fourClockD₁ z*v+7*fourClockD₀ z)=0 := by
    unfold fourClockD at d
    unfold fourClockDD at e
    linear_combination 7*fourClockD₃ z*d-fourClockD₃ z*v*e
  have q := (mul_eq_zero.mp c).resolve_left lead
  unfold fourRearARead0 fourRearARead1 fourClockDD at *
  linear_combination 7*fourClockD₃ z*q-4*fourClockD₂ z*e

theorem fourRearA_resultant_factored (z : K) :
    7*fourClockD₃ z*(fourRearARead0 z)^2-
      3*fourClockD₂ z*fourRearARead0 z*fourRearARead1 z+
      fourClockD₁ z*(fourRearARead1 z)^2=
    21952000*(z-2)*(z^2-10*z+10)^2*fourRearAF16 z := by
  unfold fourRearARead0 fourRearARead1 fourRearAF16 fourClockD₃ fourClockD₂ fourClockD₁ fourClockD₀
    scaledLegendre3 scaledLegendre4
  ring

theorem fourRearA_degree16_earned {z v : K} (lead : fourClockD₃ z≠0)
    (d : fourClockD z v=0) (e : fourClockDD z v (2*v)=0) :
    fourRearAF16 z=0 ∧ fourRearARead0 z+v*fourRearARead1 z=0 := by
  have ar := fourRearA_linear_read lead d e
  have rr : fourRearARead0 z= -v*fourRearARead1 z := by linear_combination ar
  have u0 : 7*fourClockD₃ z*(fourRearARead0 z)^2-
      3*fourClockD₂ z*fourRearARead0 z*fourRearARead1 z+fourClockD₁ z*(fourRearARead1 z)^2=0 := by
    rw [rr]
    unfold fourClockDD at e
    linear_combination (fourRearARead1 z)^2*e
  rw [fourRearA_resultant_factored] at u0
  rw [fourClockD₃_factor] at lead
  have a : z-2≠0 := fun t=>lead (by rw [t,mul_zero,zero_mul])
  have b : z^2-10*z+10≠0 := fun t=>lead (by rw [t,mul_zero])
  exact ⟨(mul_eq_zero.mp u0).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) a) (pow_ne_zero _ b)),ar⟩

theorem actual_four_clock_rear_A_projection {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (rg : RearTapGuard γ A b true) :
    let z := γ⁻¹
    let v := rearFirstGap γ A
    fourRearAF16 z=0 ∧ fourRearARead0 z+v*fourRearARead1 z=0 := by
  intro z v
  obtain ⟨q,n⟩ := actual_four_clock_rear_cuts ho ha hd hγ cap cover
  obtain ⟨b5,h⟩ := rg
  rcases n with z0|p
  · exact (b5 z0.1).elim
  rcases p.2 with z0|a
  · exact (h z0.1.tapZero).elim
  exact fourRearA_degree16_earned (actual_four_clock_D_leader_ne ho ha hd hγ cap cover) q a.2

#print axioms fourRearA_linear_read
#print axioms fourRearA_resultant_factored
#print axioms actual_four_clock_rear_A_projection

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
