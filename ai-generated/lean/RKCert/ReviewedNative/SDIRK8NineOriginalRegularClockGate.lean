module

public import RKCert.ReviewedNative.SDIRK8RegularWordBilinear
public import RKCert.ReviewedNative.SDIRK8NineOriginalNoVerticalEnd

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open SmallProjectiveCubicCut ShiftedWords DepthEight.Accelerated MiddleWords GradedPathHeight
open GradedPathHeight.MiddlePencil
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

def blocks (g t u : K) (w : List (Letter K)) : NineCells K:=reflected (rawCells g t u w)

/-- The three actual equations at the two fourth clocks, in their own orientations. -/
theorem paid_rows (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    let a:=nodes A (F.spine.node 3)
    let d:=1-nodes A (F.spine.node 6)
    let read:=blocks g F.t F.u
    Gates (shifted (read []) a d) (shifted (read [.mark 0]) a d)
      (shifted (read [.hop g]) a d) := by
  let a:=nodes A (F.spine.node 3)
  let y:=nodes A (F.spine.node 6)
  have p:=reflect_gates _ _ _ (F.original_middle_gates o h)
  change Gates (shifted (reflected _) a (1-y)) (shifted (reflected _) a (1-y)) (shifted (reflected _) a (1-y))
  rw [reflected_words,reflected_words,reflected_words,sub_sub_cancel]
  exact p

/-- Rank-free and denominator-free: even when all maximal minors vanish, the
actual opening parameters satisfy the clock cofactor equation. -/
theorem original_gate (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    let read:=blocks g F.t F.u
    Segre.gate (strictForm (read [.hop g])) (mixedForm (read []) (read [.hop g]))
      (mixedForm (read [.mark 0]) (read [.hop g]))=0:=
  cofactor_zero _ _ _ _ _ (paid_rows F o h)

def ratioGuard (g U V : K):=g^4*U^3*(U-1)^2*(U-2)*V^3*(V-1)^2*(V-2)

/-- These are precisely the nonconstant factors cancelled in the primitive clock
equation; they do not assume unequal opening ratios or any property of the defects. -/
theorem ratioGuard_ne (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j)
    (F : Frame A b g) : ratioGuard g (F.t/g) (F.u/g)≠0 := by
  have e:=F.ends o lo ng hd
  obtain ⟨a,b₀,c,d⟩:=Hybrid.PaidSextic.no_vertical_end_on_nine_edges o w lo ng hd walk F
  have off (z k : K) (z0 : z≠k*g) : z/g-k≠0:=by
    intro h
    exact z0 ((div_eq_iff ng).mp (sub_eq_zero.mp h))
  have x1:=off F.t 1 (by simpa only [one_mul] using a)
  have y1:=off F.u 1 (by simpa only [one_mul] using b₀)
  have x2:=off F.t 2 c
  have y2:=off F.u 2 d
  unfold ratioGuard
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ ng) (pow_ne_zero _ (div_ne_zero e.live_front ng)))
    (pow_ne_zero _ x1)) x2) (pow_ne_zero _ (div_ne_zero e.live_rear ng))) (pow_ne_zero _ y1)) y2

end RKResearch.Certified.Graded.DepthNine.RegularClock
