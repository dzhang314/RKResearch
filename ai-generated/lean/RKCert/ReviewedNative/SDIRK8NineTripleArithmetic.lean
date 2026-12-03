module

public import RKCert.ReviewedNative.SDIRK8NineReflectedTriplet
public import RKCert.ReviewedNative.SDIRK8ShortPencilMonomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three marks between two hops have zero second difference in the
true integral model. The two lost-ratio head monomials fix the first
clock. Neither identity presupposes a clock or chooses an opposite root. -/
namespace RKResearch.Certified.Graded.DepthNine.ThreeClocks
open GradedPathHeight ShiftedWords CubicReads DepthEight.Accelerated DepthEight.ShortFace OrientedPencil
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem split (g t u : K) (w : List (Letter K)) :
    trace g t u w=(-slope g u)*oneRead g t (w++dualMark g u)-
      feedCoefficient g u*oneRead g t (w++twiceHop g) := rfl

set_option maxHeartbeats 800000 in
theorem one_second (g t : K) (w : List (Letter K)) :
    oneRead g t (.hop g::.hop g::.mark 0::w)-
      2*oneRead g t (.hop g::.mark 0::.hop g::w)+oneRead g t (.mark 0::.hop g::.hop g::w)=0 := by
  norm_num [oneRead,frontMark,twiceHop,model]
  ring

theorem second_difference (g t u : K) :
    stamp2 g t u-2*stamp1 g t u+stamp0 g t u=0 := by
  simp only [stamp0,stamp1,stamp2,split,List.cons_append,List.nil_append]
  linear_combination (-slope g u)*one_second g t (dualMark g u)-
    feedCoefficient g u*one_second g t (twiceHop g)

theorem Reads.progression {g t u a b c : K} (h : Reads g t u a b c) (live : rawD g t u≠0) :
    c=2*b-a := by
  have eq:=second_difference g t u
  rw [h.last,h.middle,h.first] at eq
  have vanish : (c-(2*b-a))*rawD g t u=0:=by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_right live)

private theorem one_phase_one (g : K) (w : List (Letter K)) :
    oneRead g (g*1) (.mark 0::w)=2*(oneRead g (g*1) (.hop g::w)+g*oneRead g (g*1) w) := by
  simp only [mono_one,model]
  norm_num
  ring

private theorem one_phase_two (g : K) (w : List (Letter K)) :
    oneRead g (g*2) (.mark 0::w)=oneRead g (g*2) (.hop g::w)+g*oneRead g (g*2) w := by
  simp only [mono_two,model]
  norm_num
  ring

theorem first_phase_one (g u : K) : stamp0 g (g*1) u=2*(rawM g (g*1) u+g*rawD g (g*1) u) := by
  simp only [stamp0,rawM,rawD,split,List.cons_append,List.nil_append,one_phase_one]
  ring

theorem first_phase_two (g u : K) : stamp0 g (g*2) u=rawM g (g*2) u+g*rawD g (g*2) u := by
  simp only [stamp0,rawM,rawD,split,List.cons_append,List.nil_append,one_phase_two]
  ring

theorem oriented_progression {g t u a b c : K} (reads : Reads g t u a b c) (live : rawD g t u≠0)
    (m : rawM g t u=0) (phase : t=g ∨ t=2*g) :
    c=2*b-a ∧ ((t=g ∧ a=2*g) ∨ (t=2*g ∧ a=g)) := by
  refine ⟨reads.progression live,?_⟩
  rcases phase with h|h
  · have q:=first_phase_one g u
    rw [show g*1=t from (mul_one g).trans h.symm,reads.first,m,zero_add] at q
    exact Or.inl ⟨h,mul_right_cancel₀ live (by linear_combination q)⟩
  · have q:=first_phase_two g u
    rw [show g*2=t from (mul_comm _ _).trans h.symm,reads.first,m,zero_add] at q
    exact Or.inr ⟨h,mul_right_cancel₀ live q⟩

end RKResearch.Certified.Graded.DepthNine.ThreeClocks
