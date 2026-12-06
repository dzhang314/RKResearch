module

public import RKCert.ReviewedNative.SDIRK8NineOriginalRegularClockCore
public import RKCert.ReviewedNative.SDIRK8DelayedRatioScalar
public import RKCert.ReviewedNative.SDIRK8CleanOpeningVerticalOneGuard
public import RKCert.ReviewedNative.SDIRK8CleanOpeningVerticalTwoGuard
public import RKCert.ReviewedNative.SDIRK8SinglePaidOnePair0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOnePair1
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneTables
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoPair0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoPair1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearHop0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearHop1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearMass0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearMass1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearClock0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearClock1
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Pay the actual six ratio factors on the clean first-opening
chart without the general vertical-end exclusion. Only two fourth
eliminants per rear vertical chart are needed. No source-only defect
or opposite-beta assumption is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open RegularClock DelayedRatio
open GradedPathHeight GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes
open Hybrid Hybrid.PaidSextic Graded.VerticalSexticProjection
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

private theorem clean_ratio_nonexceptional (u : K) (clean : beta u=0) :
    u≠0 ∧ u≠1 ∧ u≠2 := by
  refine ⟨?_,?_,?_⟩
  · intro h
    subst u
    norm_num [beta] at clean
  · intro h
    subst u
    norm_num [beta] at clean
  · intro h
    subst u
    norm_num [beta] at clean

/-- The old rear-table entry proofs alone suffice. The other six
front-table proof modules are not needed for the clean chart. -/
private theorem table_two_rear (g v a : K) :
    litCell false g (v*g) (2*g) a = modelTable dataTwo g v a := by
  funext k i j
  cases k <;> cases i <;> cases j
  · exact readTwoRearHop00 g v a
  · exact readTwoRearHop01 g v a
  · exact readTwoRearHop10 g v a
  · exact readTwoRearHop11 g v a
  · exact readTwoRearMass00 g v a
  · exact readTwoRearMass01 g v a
  · exact readTwoRearMass10 g v a
  · exact readTwoRearMass11 g v a
  · exact readTwoRearClock00 g v a
  · exact readTwoRearClock01 g v a
  · exact readTwoRearClock10 g v a
  · exact readTwoRearClock11 g v a

private theorem clean_one_rear (g u : K) (ng : g≠0) (clean : beta u=0)
    (h : ∀ i j,eliminant i j false g (u*g) g=0) : False := by
  obtain ⟨u0,u1,u2⟩:=clean_ratio_nonexceptional u clean
  have source (i j : GateId) :
      twoPoint (modelTable dataOne g u 0) (modelTable dataOne g u 1) i j=0 := by
    rw [←tableOneRear g u 0,←tableOneRear g u 1]
    exact twoPoint_original_zero h i j
  exact One.clean_forms_excluded g u clean
    (archived_zero _ .strict .mass _ 688128 22 g u (by norm_num) ng u0 u1 u2 (source _ _) onePair0)
    (archived_zero _ .strict .clock _ 688128 22 g u (by norm_num) ng u0 u1 u2 (source _ _) onePair1)

private theorem clean_two_rear (g u : K) (ng : g≠0) (clean : beta u=0)
    (h : ∀ i j,eliminant i j false g (u*g) (2*g)=0) : False := by
  obtain ⟨u0,u1,u2⟩:=clean_ratio_nonexceptional u clean
  have source (i j : GateId) :
      twoPoint (modelTable dataTwo g u 0) (modelTable dataTwo g u 1) i j=0 := by
    rw [←table_two_rear g u 0,←table_two_rear g u 1]
    exact twoPoint_original_zero h i j
  exact Two.clean_forms_excluded g u clean
    (archived_zero _ .strict .mass _ 462422016 24 g u (by norm_num) ng u0 u1 u2 (source _ _) twoPair0)
    (archived_zero _ .strict .clock _ 462422016 24 g u (by norm_num) ng u0 u1 u2 (source _ _) twoPair1)

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

omit [CharZero K] in
private theorem clean_frame_walk (F : Frame A b g) : ∃j,Steps (edgeMatrix A g) b 9 j :=
  ⟨F.spine.node 0,F.spine.node 1,F.spine.edge 0,F.spine.node 2,F.spine.edge 1,
    F.spine.node 3,F.spine.edge 2,F.spine.node 4,F.spine.edge 3,
    F.spine.node 5,F.spine.edge 4,F.spine.node 6,F.spine.edge 5,
    F.spine.node 7,F.spine.edge 6,F.spine.node 8,F.spine.edge 7,
    F.spine.node 9,F.spine.edge 8,F.spine.terminal⟩

theorem actual_clean_rear_nonvertical (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) : F.u/g≠1 ∧ F.u/g≠2 := by
  obtain ⟨J,_,_,rear⟩:=actual_fourth_clock_eliminants o F.width.le lo ng hd (clean_frame_walk F)
  have same (i : Fin 10) : J.spine.node i=F.spine.node i :=
    Fin.ext ((J.index i).trans (F.index i).symm)
  have jt : J.t=F.t := by unfold Frame.t; rw [same]
  have ju : J.u=F.u := by unfold Frame.u; rw [same]
  have hu : F.t/g*g=F.t := div_mul_cancel₀ _ ng
  constructor
  · intro z
    have v : F.u=g := by simpa only [one_mul] using (div_eq_iff ng).mp z
    have vj : J.u=g := ju.trans v
    exact clean_one_rear g (F.t/g) ng clean (by
      simpa only [jt,vj,hu] using rear (Or.inl vj))
  · intro z
    have v : F.u=2*g := (div_eq_iff ng).mp z
    have vj : J.u=2*g := ju.trans v
    exact clean_two_rear g (F.t/g) ng clean (by
      simpa only [jt,vj,hu] using rear (Or.inr vj))

/-- The physical clean first-opening condition earns the entire
primitive clock guard, even if every fourth cofactor vanishes. -/
theorem actual_clean_ratio_guard_ne (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) : ratioGuard g (F.t/g) (F.u/g)≠0 := by
  have e:=F.ends o lo ng hd
  obtain ⟨x0,x1,x2⟩:=clean_ratio_nonexceptional (F.t/g) clean
  obtain ⟨y1,y2⟩:=actual_clean_rear_nonvertical F o lo ng hd clean
  unfold ratioGuard
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ ng) (pow_ne_zero _ x0))
    (pow_ne_zero _ (sub_ne_zero.mpr x1))) (sub_ne_zero.mpr x2))
    (pow_ne_zero _ (div_ne_zero e.live_rear ng)))
    (pow_ne_zero _ (sub_ne_zero.mpr y1))) (sub_ne_zero.mpr y2)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
