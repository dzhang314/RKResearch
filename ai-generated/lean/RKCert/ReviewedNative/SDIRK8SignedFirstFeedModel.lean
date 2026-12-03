module

public import RKCert.ReviewedNative.SDIRK8SignedFeedEliminated
public import RKCert.ReviewedNative.GradedReflectedCutSchedule
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile IntegralWord CubicReads
variable {K : Type*} [Field K] [CharZero K]

theorem reflected_first_mark (g y : K) : v1 g 1 ⟨1-y,1⟩= -v1 g 5 ⟨y,1⟩ := by
  have eq:=Mirror.scale_reverse g (-1) [] [(6,y)] [(1,1-y)] [] rfl rfl
  rw [mask0_6,mask1_0] at eq
  linear_combination eq

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

/-- Original order, not a normalized reflected tableau, supplies the
same physical first-feed polynomial on the reflected penultimate clock. -/
theorem signed_first_feed_model (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ j,A j j=g) {z u k : Fin s} (seven : D.Alone 7 z) (six : D.Alone 6 u)
    (five : D.Alone 5 k) (walk : ∃ q,Steps (edgeMatrix A g) b 7 q) :
    liveCubic g (1-nodes A u)=0 := by
  have m:=signed_feed_scaled o width low nz hd seven six five walk
  let y:=nodes A u
  change g^2*(3*(1-g-y)-2*g)*(-v1 g 5 ⟨y,1⟩)-
    (4*(1-g-y)*g^2-headBeta g (1-g-y)*(2*g-(1-g-y)))*v0 g=0 at m
  change liveCubic g (1-y)=0
  rw [liveCubic,reflected_first_mark]
  unfold headBeta at m
  linear_combination m

end RKResearch.Certified.Graded.RearRead
