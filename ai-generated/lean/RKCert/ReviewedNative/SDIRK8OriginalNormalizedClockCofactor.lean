module

public import RKCert.ReviewedNative.SDIRK8NineOriginalRegularClockGate

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open SmallProjectiveCubicCut ShiftedWords GradedPathHeight
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

/-- This is the structured physical cofactor; no dense tensor or denominator
division is built into its definition. -/
def cofactor (g U V : K) : K :=
  let read:=blocks g (g*U) (g*V)
  Segre.gate (strictForm (read [.hop g])) (mixedForm (read []) (read [.hop g]))
    (mixedForm (read [.mark 0]) (read [.hop g]))

theorem original_normalized (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∀F : Frame A b g,cofactor g (F.t/g) (F.u/g)=0 ∧ ratioGuard g (F.t/g) (F.u/g)≠0 := by
  intro F
  constructor
  · have front : g*(F.t/g)=F.t:=by field_simp
    have rear : g*(F.u/g)=F.u:=by field_simp
    unfold cofactor
    rw [front,rear]
    exact original_gate F o (F.ends o lo ng hd)
  · exact ratioGuard_ne o w lo ng hd walk F

end RKResearch.Certified.Graded.DepthNine.RegularClock
