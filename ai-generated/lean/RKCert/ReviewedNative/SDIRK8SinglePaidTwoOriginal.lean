module

public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoPair0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoPair1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoPair2
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoTables
public import RKCert.ReviewedNative.SDIRK8SingularProjectionTwoExit

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

open Graded.VerticalSexticProjection
variable {K : Type*} [Field K] [CharZero K]

theorem actualTwo_at_chart (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (source : ∀ i j,twoPoint (modelTable dataTwo g v 0) (modelTable dataTwo g v 1) i j = 0) :
    (∀ r,Bivariate.value g v (Two.forms r) = 0) ∧ eval Two.diagonal g = 0 := by
  have roots (r : Fin 3) : Bivariate.value g v (Two.forms r) = 0 := by
    fin_cases r
    · exact archived_zero _ .strict .mass _ 462422016 24 g v (by norm_num) ng v0 v1 v2 (source _ _) twoPair0
    · exact archived_zero _ .strict .clock _ 462422016 24 g v (by norm_num) ng v0 v1 v2 (source _ _) twoPair1
    · exact archived_zero _ .mass .clock _ 462422016 24 g v (by norm_num) ng v0 v1 v2 (source _ _) twoPair2
  exact ⟨roots,Two.diagonal_at_common_root g v ng roots⟩

theorem twoFront_at_original (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (h : ∀ i j,eliminant i j true g (2*g) (v*g) = 0) :
    (∀ r,Bivariate.value g v (Two.forms r) = 0) ∧ eval Two.diagonal g = 0 := by
  apply actualTwo_at_chart g v ng v0 v1 v2
  intro i j
  rw [← tableTwoFront g v 0,← tableTwoFront g v 1]
  exact twoPoint_original_zero h i j

theorem twoRear_at_original (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (h : ∀ i j,eliminant i j false g (v*g) (2*g) = 0) :
    (∀ r,Bivariate.value g v (Two.forms r) = 0) ∧ eval Two.diagonal g = 0 := by
  apply actualTwo_at_chart g v ng v0 v1 v2
  intro i j
  rw [← tableTwoRear g v 0,← tableTwoRear g v 1]
  exact twoPoint_original_zero h i j


end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
