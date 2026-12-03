module

public import RKCert.ReviewedNative.GradedSignedShiftOperators
public import RKCert.ReviewedNative.SDIRK8SignedCubicProgram
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
/-! Instead of assuming reflected order, the shifted cubic profile is
tested against every affordable ordinary tree via its original size. -/
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords
variable {I K : Type*} [Fintype I] [Field K]

def signedSecond (A : Matrix I I K) (b : I→K) : I→K :=
  (2:K) • reverseStep A 0 (reverseMark A 0 b)-reverseMark A 0 (reverseMark A 0 b)

def signedThird (A : Matrix I I K) (b : I→K) (g : K) : I→K :=
  let M:=reverseStep A g
  let H:=reverseMark A g
  (2:K) • M (H (H b))-M (M (H b))-H (M (H b))

def shiftedThirdTerms (g : K) : List (K×List (Letter K)) :=
  [(2,[.hop g,.mark (1-g),.mark (1-g)]),(1,[.hop g,.hop g,.mark (1-g)]),
    (-1,[.mark (1-g),.hop g,.mark (1-g)])]

theorem second_combo (A : Matrix I I K) (b : I→K) :
    combination A b (secondTerms K)=signedSecond A b := by
  simp only [secondTerms,combination,wordRow,adj_mark_one,adj_hop,map_neg,neg_neg,
    add_zero,signedSecond]
  ext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem third_combo (A : Matrix I I K) (b : I→K) (g : K) :
    combination A b (shiftedThirdTerms g)=signedThird A b g := by
  simp only [shiftedThirdTerms,combination,wordRow,adj_mark_shift,adj_hop,map_neg,neg_neg,
    add_zero,signedThird]
  ext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem shifted_paid [CharZero K] {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b) (g : K) :
    signedSecond A b∈silentRows A 4 ∧
    reverseStep A g (signedSecond A b)∈silentRows A 4 ∧ signedThird A b g∈silentRows A 4 := by
  have q : signedSecond A b∈silentRows A 5:=by rw [←second_combo];exact (term_membership o).2.1
  refine ⟨silent_mono A (by decide : 4≤5) q,?_,?_⟩
  · rw [←adj_hop]
    exact adjAct_silent (.hop g) q
  · rw [←third_combo]
    apply combo_silent o _ (by decide)
    · intro u hu
      simp only [shiftedThirdTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl <;> exact Nat.le_refl 8
    · intro n pos top
      interval_cases n <;> norm_num [shiftedThirdTerms,scalarCombo,model] <;> ring

end RKResearch.Certified.Graded.RearRead
