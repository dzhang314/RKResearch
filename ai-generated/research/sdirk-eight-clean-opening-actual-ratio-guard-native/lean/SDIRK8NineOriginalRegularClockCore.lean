module

public import RKCert.ReviewedNative.SDIRK8RegularWordBilinear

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

end RKResearch.Certified.Graded.DepthNine.RegularClock
