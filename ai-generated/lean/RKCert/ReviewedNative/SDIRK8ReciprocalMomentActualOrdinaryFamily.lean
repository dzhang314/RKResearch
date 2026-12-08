module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryFamily
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentDirectOrdinaryIncidence
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentActualCharts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Pay the entire family of actual ordinary deck identities once.
Only the first two clocks need opening equations; the remaining
four are the literal physical clocks from the chart's realized pencil. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open DelayedRatio CubicReads

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_ordinary_deck_family (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (T : ValuationSubring K) (x U V : T)
    (hx : (x:K)*g=1) (uvalue : (U:K)=F.t/g) (vvalue : (V:K)=F.u/g) :
    RealizedOrdinaryDeckFamily T x U V (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5))
      (fourthAlpha F (x:K)) (fourthDelta F (x:K)) := by
  intro A3 A4 A5 A6 z3 z4 z5 z6
  let d:=liftedOrdinaryDeck U A3 A4 A5 A6
  have Ug : (U:K)*g=F.t:=by rw [uvalue,div_mul_cancel₀ _ ng]
  have xT : (x:K)*F.t=(U:K):=by
    rw [←Ug]
    calc
      _=(U:K)*((x:K)*g):=by ring
      _=_:=by rw [hx,mul_one]
  have p1 : ((1+U:T):K)=(x:K)*physicalSixClocks F 0:=by
    change (1:K)+(U:K)=(x:K)*nodes A (F.spine.node 1)
    unfold Frame.t at xT
    linear_combination -xT-hx
  have p2 : ((1+2*U:T):K)=(x:K)*physicalSixClocks F 1:=by
    change (1:K)+2*(U:K)=(x:K)*nodes A (F.spine.node 2)
    have f:=(F.ends o lo ng hd).front_clock
    linear_combination -(x:K)*f-2*xT-hx
  have last : (A6:K)=(x:K)*physicalSixClocks F 5:=by
    rw [z6]
    change (x:K)-(x:K)*(1-nodes A (F.spine.node 6))=(x:K)*nodes A (F.spine.node 6)
    ring
  have actual (j : Fin 6) : (d j:K)=(x:K)*physicalSixClocks F j := by
    fin_cases j
    · exact p1
    · exact p2
    · exact z3
    · exact z4
    · exact z5
    · exact last
  change ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(d j:K))=0
  rw [uvalue,vvalue]
  exact actual_direct_ordinary_deck_minor F o lo ng hd clean sourceOnly opposite (x:K)
    (fun j=>(d j:K)) hx actual

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
