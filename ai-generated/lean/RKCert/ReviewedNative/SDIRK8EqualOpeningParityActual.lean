module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityExclusion
public import RKCert.ReviewedNative.SDIRK8FourthLocalCubicCalibration
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalSpectrum

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open RKResearch GradedPathHeight ShiftedWords Interpolation DelayedRatio Opening
open RegularClock.FrontClock

variable {K : Type*} [Field K] [CharZero K]

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

structure OpeningGuards (u : K) : Prop where
  u0 : u≠0
  u1 : u-1≠0
  u2 : u-2≠0
  k : feed u≠0
  beta : DelayedRatio.beta u≠0
  chi : cubic u≠0

theorem actual_front_opening_guards (T : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) : OpeningGuards (T.t/g) := by
  let e := T.ends o lo ng hd
  have walk : ∃i,Steps (edgeMatrix A g) b 9 i :=
    ⟨T.spine.node 0,T.spine.node 1,T.spine.edge 0,T.spine.node 2,T.spine.edge 1,
      T.spine.node 3,T.spine.edge 2,T.spine.node 4,T.spine.edge 3,T.spine.node 5,T.spine.edge 4,
      T.spine.node 6,T.spine.edge 5,T.spine.node 7,T.spine.edge 6,T.spine.node 8,T.spine.edge 7,
      T.spine.node 9,T.spine.edge 8,T.spine.terminal⟩
  obtain ⟨notOne,_,notTwo,_⟩ :=
    Hybrid.PaidSextic.no_vertical_end_on_nine_edges o T.width.le lo ng hd walk T
  obtain ⟨kf,defects⟩:=forward_defects T o lo ng hd e
  have localLive (j : Fin 3) : localDefect (T.t/g) j≠0 := by
    rw [←defects]
    exact div_ne_zero (dirty _) (pow_ne_zero _ ng)
  have u1 : T.t/g-1≠0 := by
    intro z
    apply notOne
    simpa only [one_mul] using (div_eq_iff ng).mp (sub_eq_zero.mp z)
  have u2 : T.t/g-2≠0 := fun z=>notTwo ((div_eq_iff ng).mp (sub_eq_zero.mp z))
  have cub : cubic (T.t/g)≠0 := by
    intro h
    apply localLive 2
    change (-beta (T.t/g)*cubic (T.t/g))/feed (T.t/g)=0
    rw [h,mul_zero,zero_div]
  exact ⟨div_ne_zero e.live_front ng,u1,u2,kf,localLive 1,cub⟩

theorem actual_repeated_scale_sign (T : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0)
    (same : T.u/g=T.t/g) (D0 : Split337.carrier g (T.t/g)=0) (f : Fit T) :
    f.lam=1 ∨ f.lam=-1 := by
  have w := actual_front_opening_guards T o lo ng hd dirty
  have rear := f.rear
  rw [same] at rear
  exact exclude_other_scales f.front rear ng w.u0 w.u2 w.k w.beta w.chi D0

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
