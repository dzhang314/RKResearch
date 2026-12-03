module

public import RKCert.ReviewedNative.GradedSignedShiftOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
/-! A literal length-four signed commutator. It has three strict hops,
so each of its three terms vanishes separately through reverse height
two; its scalar profile is zero by original order eight. -/
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords
variable {I K : Type*} [Fintype I] [Field K]

def signedFourth (A : Matrix I I K) (b : I→K) (g : K) : I→K :=
  let M:=reverseStep A g
  let H:=reverseMark A g
  (2:K) • M (H (M (M b)))-M (M (H (M b)))-H (M (M (M b)))

def fourthTerms (g : K) : List (K×List (Letter K)) :=
  [(-2,[.hop g,.mark (1-g),.hop g,.hop g]),(1,[.hop g,.hop g,.mark (1-g),.hop g]),
    (1,[.mark (1-g),.hop g,.hop g,.hop g])]

theorem fourth_combo (A : Matrix I I K) (b : I→K) (g : K) :
    combination A b (fourthTerms g)=signedFourth A b g := by
  simp only [fourthTerms,combination,wordRow,adj_mark_shift,adj_hop,map_neg,
    add_zero,signedFourth]
  ext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem fourth_paid [CharZero K] {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b) (g : K) :
    signedFourth A b g∈silentRows A 3 := by
  rw [←fourth_combo]
  apply combo_silent o _ (by decide)
  · intro u hu
    simp only [fourthTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl <;> exact Nat.le_refl 8
  · intro n pos top
    interval_cases n <;> norm_num [fourthTerms,scalarCombo,model] <;> ring

end RKResearch.Certified.Graded.RearRead
