module

public import RKCert.ReviewedNative.SDIRK8NineOriginalPooled
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The ten original clock coordinates before pooling. The middle free
coordinate obeys its own original integral read; the two-hop scalar is
paid nonzero, not an assumed interpolation pivot. -/
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords RearRead FrontRead CubicReads DepthEight.ShortFace
open scoped Matrix
variable {K : Type*} [Field K]

namespace ThreeClocks

def ten (g t u a m : K) (i : Fin 10) : K :=
  match i.val with
  | 0=>g | 1=>g+t | 2=>g+2*t | 3=>g+3*t | 4=>a | 5=>m | 6=>2*m-a
  | 7=>1-g-2*u | 8=>1-g-u | _=>1-g

structure LostTen (c : Fin 10→K) (g t u : K) : Prop where
  coordinates : c=ten g t u (c 4) (c 5)
  phase : (t=g ∧ c 4=2*g) ∨ (t=2*g ∧ c 4=g)
  middle : stamp1 g t u=c 5*rawD g t u
  live : rawD g t u≠0

end ThreeClocks

namespace Frame
variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

omit [CharZero K] in
theorem original_six_end_clocks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) :
    let c:=nodes A ∘ F.spine.node
    c 0=g ∧ c 1=g+F.t ∧ c 2=g+2*F.t ∧ c 7=1-g-2*F.u ∧ c 8=1-g-F.u ∧ c 9=1-g := by
  have st:=F.frontChain.window.zero (1:Fin s→K)
  rw [first_hop] at st
  change nodes A (F.spine.node 0)-g*1=0 at st
  have c2:=h.front_clock
  have c7:=h.rear_clock
  change nodes A (F.spine.node 2)-g=2*F.t at c2
  change 1-g-nodes A (F.spine.node 7)=2*F.u at c7
  have sink:=top_sink F.cover (cover_full o F.width.le lo ng hd F.cover) (F.alone 9).2.1
  change nodes A (F.spine.node 0)=_ ∧ nodes A (F.spine.node 1)=_ ∧ nodes A (F.spine.node 2)=_ ∧
    nodes A (F.spine.node 7)=_ ∧ nodes A (F.spine.node 8)=_ ∧ nodes A (F.spine.node 9)=_
  refine ⟨?_,?_,?_,?_,?_,(sink_data o F.width.le lo g ng hd sink).2⟩
  · simpa only [mul_one,sub_eq_zero] using st
  · unfold Frame.t
    ring
  · linear_combination c2
  · linear_combination -c7
  · unfold Frame.u rearShift
    ring

theorem lost_front_ten (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    ThreeClocks.LostTen (nodes A ∘ F.spine.node) g F.t F.u := by
  obtain ⟨st,c1,c2,c7,c8,c9⟩:=F.original_six_end_clocks o lo ng hd h
  obtain ⟨prog,phase⟩:=F.lost_front_grid o lo ng hd h lost
  obtain ⟨nz,marks⟩:=F.front_delayed_clocks o ng h lost
  refine ⟨?_,phase,marks.middle,nz⟩
  funext j
  fin_cases j
  · exact st
  · exact c1
  · exact c2
  · change nodes A (F.spine.node 3)=g+3*F.t
    linear_combination F.front_missing_clock o lo ng hd h lost
  · rfl
  · rfl
  · exact prog
  · exact c7
  · exact c8
  · exact c9

theorem lost_rear_ten (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    ThreeClocks.LostTen ((1-nodes A) ∘ F.rearSites) g F.u F.t := by
  obtain ⟨st,c1,c2,c7,c8,c9⟩:=F.original_six_end_clocks o lo ng hd h
  change nodes A (F.spine.node 0)=_ at st
  change nodes A (F.spine.node 1)=_ at c1
  change nodes A (F.spine.node 2)=_ at c2
  change nodes A (F.spine.node 7)=_ at c7
  change nodes A (F.spine.node 8)=_ at c8
  change nodes A (F.spine.node 9)=_ at c9
  obtain ⟨prog,phase⟩:=F.lost_rear_grid o lo ng hd h lost
  obtain ⟨nz,marks⟩:=F.missing_rear_oriented o ng h lost
  refine ⟨?_,phase,marks.middle,nz⟩
  funext j
  fin_cases j
  · change 1-nodes A (F.spine.node 9)=g
    linear_combination -c9
  · change 1-nodes A (F.spine.node 8)=g+F.u
    linear_combination -c8
  · change 1-nodes A (F.spine.node 7)=g+2*F.u
    linear_combination -c7
  · change 1-nodes A (F.spine.node 6)=g+3*F.u
    have c6:=F.rear_missing_clock o lo ng hd h lost
    change 1-g-nodes A (F.spine.node 6)=3*F.u at c6
    linear_combination c6
  · rfl
  · rfl
  · exact prog
  · change 1-nodes A (F.spine.node 2)=1-g-2*F.t
    linear_combination -c2
  · change 1-nodes A (F.spine.node 1)=1-g-F.t
    linear_combination -c1
  · change 1-nodes A (F.spine.node 0)=1-g
    linear_combination -st

end Frame
end RKResearch.Certified.Graded.DepthNine
