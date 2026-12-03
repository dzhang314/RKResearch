module

public import RKCert.ReviewedNative.SDIRK8SinglePaidOnePair0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOnePair1
public import RKCert.ReviewedNative.SDIRK8SinglePaidOnePair2
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneTables
public import RKCert.ReviewedNative.SDIRK8SingularProjectionOneExit

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

open Graded.VerticalSexticProjection
variable {K : Type*} [Field K] [CharZero K]

theorem actualOne_at_chart (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (source : ∀ i j,twoPoint (modelTable dataOne g v 0) (modelTable dataOne g v 1) i j = 0) :
    (∀ r,Bivariate.value g v (One.forms r) = 0) ∧ eval One.diagonal g = 0 := by
  have roots (r : Fin 3) : Bivariate.value g v (One.forms r) = 0 := by
    fin_cases r
    · exact archived_zero _ .strict .mass _ 688128 22 g v (by norm_num) ng v0 v1 v2 (source _ _) onePair0
    · exact archived_zero _ .strict .clock _ 688128 22 g v (by norm_num) ng v0 v1 v2 (source _ _) onePair1
    · exact archived_zero _ .mass .clock _ 688128 22 g v (by norm_num) ng v0 v1 v2 (source _ _) onePair2
  exact ⟨roots,One.diagonal_at_common_root g v ng roots⟩

theorem oneFront_at_original (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (h : ∀ i j,eliminant i j true g g (v*g) = 0) :
    (∀ r,Bivariate.value g v (One.forms r) = 0) ∧ eval One.diagonal g = 0 := by
  apply actualOne_at_chart g v ng v0 v1 v2
  intro i j
  rw [← tableOneFront g v 0,← tableOneFront g v 1]
  exact twoPoint_original_zero h i j

theorem oneRear_at_original (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (h : ∀ i j,eliminant i j false g (v*g) g = 0) :
    (∀ r,Bivariate.value g v (One.forms r) = 0) ∧ eval One.diagonal g = 0 := by
  apply actualOne_at_chart g v ng v0 v1 v2
  intro i j
  rw [← tableOneRear g v 0,← tableOneRear g v 1]
  exact twoPoint_original_zero h i j


end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
