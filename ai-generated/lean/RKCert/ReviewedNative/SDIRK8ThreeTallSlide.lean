module

public import RKCert.ReviewedNative.SDIRK8OneEndedNoLoss
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Sliding an end clock across three strict scalar integrations pays
the third tall read from the fourth and fifth and two true marked
reads. No commutator identity is required of the stage matrix. -/
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

private theorem triple_slide_word (g : K) (p q : Letter K) :
    model [p,q,.hop g,.hop g,.hop g,.hop g,.mark 0] 1 -
      model [p,q,.hop g,.mark 0,.hop g,.hop g,.hop g] 1 =
    3*(model [p,q,.hop g,.hop g,.hop g,.hop g,.hop g] 1 +
      2*g*model [p,q,.hop g,.hop g,.hop g,.hop g] 1 + g^2*model [p,q,.hop g,.hop g,.hop g] 1) := by
  cases p
  all_goals cases q
  all_goals norm_num [model]
  all_goals ring

theorem third_slide (g t : K) :
    oneRead g t [.hop g,.hop g,.hop g,.hop g,.mark 0] -
    oneRead g t [.hop g,.mark 0,.hop g,.hop g,.hop g] =
    3*(oneRead g t [.hop g,.hop g,.hop g,.hop g,.hop g] +
      2*g*oneRead g t [.hop g,.hop g,.hop g,.hop g] + g^2*oneRead g t [.hop g,.hop g,.hop g]) := by
  unfold oneRead
  simp only [frontMark,twiceHop,List.cons_append,List.nil_append]
  linear_combination slope g t*triple_slide_word g (.hop g) (.mark (g+t)) -
    feedCoefficient g t*triple_slide_word g (.hop g) (.hop g)

theorem no_last_three (g t : K) (ng : g≠0)
    (c : oneRead g t [.hop g,.hop g,.hop g]=0)
    (d : oneRead g t [.hop g,.hop g,.hop g,.hop g]=0)
    (e : oneRead g t [.hop g,.hop g,.hop g,.hop g,.hop g]=0) : False := by
  apply no_obstruction g t ng
  rw [read_scan] at c d e
  change (origins g (seed g t [])).c=0 at c
  change (origins g (seed g t [])).d=0 at d
  refine ⟨e,?_,?_⟩
  · unfold sTest
    rw [c,d]
    ring
  · unfold rTest
    rw [c,d]
    ring

theorem no_four_last_words (g t : K) (ng : g≠0)
    (d : oneRead g t [.hop g,.hop g,.hop g,.hop g]=0)
    (e : oneRead g t [.hop g,.hop g,.hop g,.hop g,.hop g]=0)
    (a : oneRead g t [.hop g,.hop g,.hop g,.hop g,.mark 0]=0)
    (b : oneRead g t [.hop g,.mark 0,.hop g,.hop g,.hop g]=0) : False := by
  have z:=third_slide g t
  rw [a,b,d,e] at z
  have p : (3:K)*(g^2*oneRead g t [.hop g,.hop g,.hop g])=0:=by
    simpa only [sub_self,mul_zero,zero_add] using z.symm
  exact no_last_three g t ng ((mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (by norm_num))).resolve_left (pow_ne_zero 2 ng)) d e

end RKResearch.Certified.Graded.DepthEight.LostHead
