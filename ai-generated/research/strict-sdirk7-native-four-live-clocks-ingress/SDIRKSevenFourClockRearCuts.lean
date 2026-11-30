module
public import SDIRKSevenFourLiveLegendre
public import SDIRKSevenTerminalGhostRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

def fourClockD₃ (z : K) : K := 70*scaledLegendre3 z (z-1)
def fourClockD₂ (z : K) : K :=
  (-280*(z-1)+140*z)*scaledLegendre3 z (z-1)+20*scaledLegendre4 z (z-1)
def fourClockD₁ (z : K) : K :=
  (420*(z-1)^2-420*z*(z-1)+90*z^2)*scaledLegendre3 z (z-1)-
  (60*(z-1)-30*z)*scaledLegendre4 z (z-1)
def fourClockD₀ (z : K) : K :=
  (-280*(z-1)^3+420*z*(z-1)^2-180*z^2*(z-1)+20*z^3)*scaledLegendre3 z (z-1)+
  (60*(z-1)^2-60*z*(z-1)+12*z^2)*scaledLegendre4 z (z-1)
def fourClockD (z v : K) : K :=
  fourClockD₃ z*v^3+fourClockD₂ z*v^2+fourClockD₁ z*v+fourClockD₀ z
def fourClockDD (z v w : K) : K :=
  fourClockD₃ z*(v^2+v*w+w^2)+fourClockD₂ z*(v+w)+fourClockD₁ z

theorem fourClockD_read (z v : K) :
    v*fourClockD z v=
      scaledLegendre4 z (z-1-v)*scaledLegendre3 z (z-1)-
        scaledLegendre3 z (z-1-v)*scaledLegendre4 z (z-1) := by
  unfold fourClockD fourClockD₃ fourClockD₂ fourClockD₁ fourClockD₀
    scaledLegendre3 scaledLegendre4
  ring

theorem fourClockDdiff (z v w : K) :
    fourClockD z v-fourClockD z w=(v-w)*fourClockDD z v w := by
  unfold fourClockD fourClockDD
  ring

theorem fourClockD₃_factor (z : K) :
    fourClockD₃ z=70*(z-2)*(z^2-10*z+10) := by
  unfold fourClockD₃ scaledLegendre3
  ring

private theorem pencil_pair {α β x y p t : K}
    (nz : α≠0 ∨ β≠0) (h : α*x+β*y=0) (g : α*p+β*t=0) : y*p-x*t=0 := by
  rcases nz with e|e
  · exact (mul_eq_zero.mp (show α*(y*p-x*t)=0 from by linear_combination y*g-t*h)).resolve_left e
  · exact (mul_eq_zero.mp (show β*(y*p-x*t)=0 from by linear_combination p*h-x*g)).resolve_left e

/-- A literal live label in the reflected suffix pays the cubic
divided difference, even if the global leading coefficient is zero. -/
theorem fourClockD_of_live {z α β v : K} (vn : v≠0)
    (nz : α≠0 ∨ β≠0)
    (e : α*scaledLegendre3 z (z-1-v)+β*scaledLegendre4 z (z-1-v)=0)
    (f : α*scaledLegendre3 z (z-1)+β*scaledLegendre4 z (z-1)=0) :
    fourClockD z v=0 := by
  exact (mul_eq_zero.mp ((fourClockD_read z v).trans (pencil_pair nz e f))).resolve_left vn

/-- Literal HasOrder and a four-label cover force the exact D/D2 chart
for the low-degree support solver. The terminal-ghost branch instead
uses its actual cubic j(v)=0; no phantom sixth weight is introduced. -/
theorem actual_four_clock_rear_cuts (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) {T : Finset K}
    (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i ∈ T) :
    let z := γ⁻¹
    let v := rearFirstGap γ A
    fourClockD z v=0 ∧
      ((b 5=0 ∧ rearGhostCubic v=0) ∨
        (b 5≠0 ∧ ((RearZeroPhase γ A b ∧ fourClockDD z v (2-v)=0) ∨
          (RearArithmeticPhase γ A b ∧ fourClockDD z v (2*v)=0)))) := by
  intro z v
  let w := rearThirdGap γ A
  obtain ⟨α,β,nz,ev⟩ := actual_at_most_four_live_clock_legendre ho cap cover z (inv_ne_zero hγ)
  obtain ⟨b7,b6,_,d,_⟩ := terminal_chronology ho ha hd hγ
  have vn : v≠0 := div_ne_zero (sub_ne_zero.mpr d) hγ
  have x (i : Fin 8) : clock z A i=z*nodes A i := congrFun (clock_scale z A) i
  have x7 : clock z A 7=z-1 := by
    have e := rear_bank_clock₀ ho ha hd hγ
    change z*(1-nodes A 7)=1 at e
    rw [x]
    linear_combination -e
  have x6 : clock z A 6=z-1-v := by
    have e := rear_bank_clock₁ ho ha hd hγ
    change z*(1-nodes A 6)=1+v at e
    rw [x]
    linear_combination -e
  have x5 : clock z A 5=z-1-w := by
    have e := rear_bank_clock₂ ho ha hd hγ
    change z*(1-nodes A 5)=1+w at e
    rw [x]
    linear_combination -e
  have e7 := ev 7 b7
  have e6 := ev 6 b6
  rw [x7] at e7
  rw [x6] at e6
  have dv := fourClockD_of_live vn nz e6 e7
  refine ⟨dv,?_⟩
  by_cases b5 : b 5=0
  · exact Or.inl ⟨b5,(actual_terminal_ghost_phase ho ha hd hγ b5).cubic⟩
  have middle (wn : w≠0) (same : v≠w) : fourClockDD z v w=0 := by
    have e := ev 5 b5
    rw [x5] at e
    have g := fourClockD_of_live wn nz e e7
    have h := fourClockDdiff z v w
    rw [dv,g,sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr same)
  refine Or.inr ⟨b5,?_⟩
  rcases actual_rear_phase ho ha hd hγ b5 with p|p
  · have eq : w=2-v := p.third
    have h := middle (eq ▸ sub_ne_zero.mpr (Ne.symm p.first_ne_two)) (by
      intro e
      rw [eq] at e
      apply p.first_ne_one
      linear_combination (1/2:K)*e)
    rw [eq] at h
    exact Or.inl ⟨p,h⟩
  · have eq : w=2*v := p.third
    have h := middle (by rw [eq]; exact mul_ne_zero (by norm_num) vn) (by
      intro e
      rw [eq] at e
      apply vn
      linear_combination -e)
    rw [eq] at h
    exact Or.inr ⟨p,h⟩

#print axioms fourClockD_read
#print axioms fourClockD₃_factor
#print axioms actual_four_clock_rear_cuts
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
