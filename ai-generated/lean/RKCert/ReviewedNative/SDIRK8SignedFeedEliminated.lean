module

public import RKCert.ReviewedNative.SDIRK8SignedFirstFeedMoment
public import RKCert.ReviewedNative.GradedPathHeightAdjacentEdge
public import RKCert.ReviewedNative.SDIRK8FirstFeedModel
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words IntegralWord
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

/-- The actual cost-seven original word at slot five pays the signed
first-feed cubic, even with zero height-five mass. The minus sign
comes from centering the reflected clock on the original coordinate. -/
theorem signed_feed_scaled (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ j,A j j=g) {z u k : Fin s} (seven : D.Alone 7 z) (six : D.Alone 6 u)
    (five : D.Alone 5 k) (walk : ∃ q,Steps (edgeMatrix A g) b 7 q) :
    let y:=nodes A u
    let t:=1-g-y
    g^2*(3*t-2*g)*(-v1 g 5 ⟨y,1⟩)-(4*t*g^2-headBeta g t*(2*g-t))*v0 g=0 := by
  let N:=edgeMatrix A g
  let t:=rearShift A g u
  let y:=nodes A u
  let E:=4*t*g^2-headBeta g t*(2*g-t)
  obtain ⟨q,walk⟩:=walk
  obtain ⟨j,i,aj,lj,ai,li,tap⟩:=D.edge_at_level walk 5 (by decide)
  rw [five.2.2 j aj lj,six.2.2 i ai li] at tap
  have all:=cover_full o width low nz hd D
  have sink:=top_sink D all seven.2.1
  have sole:=before_top_only o width low nz hd D all seven six.2.1
  have v : N u k*b u≠0:=mul_ne_zero tap (neighbor_live o width low g nz hd sink sole).2
  have rowEq:=signed_feed_residual o width low nz hd seven six five.2.1 tap
  have mark:=signed_feed_moment o width low nz hd seven six five tap
  change (N u k*b u)*E=2*g^2*t*(3*t-2*g)*b k at rowEq
  change (N u k*b u)*(-oneRead N (nodes A) b 5 y)=2*t*b k*(b ⬝ᵥ fw N 7 1) at mark
  have zero : g^2*(3*t-2*g)*(-oneRead N (nodes A) b 5 y)-E*(b ⬝ᵥ fw N 7 1)=0:=by
    apply (mul_eq_zero.mp (show N u k*b u*(g^2*(3*t-2*g)*(-oneRead N (nodes A) b 5 y)-
        E*(b ⬝ᵥ fw N 7 1))=0 by
      linear_combination g^2*(3*t-2*g)*mark - (b ⬝ᵥ fw N 7 1)*rowEq)).resolve_left v
  rw [true_single o g (by decide : 5≤6),true_tall o g (by decide : 7≤7)] at zero
  change g^2*(3*t-2*g)*(-v1 g 5 ⟨y,1⟩)-E*v0 g=0
  rw [←mask0_6,←mask0_0]
  change g^2*(3*t-2*g)*(-(40320*model (oneProg g 5 y) 1))-
    E*(40320*model (List.replicate 7 (.hop g)) 1)=0
  linear_combination 40320*zero

end RKResearch.Certified.Graded.RearRead
