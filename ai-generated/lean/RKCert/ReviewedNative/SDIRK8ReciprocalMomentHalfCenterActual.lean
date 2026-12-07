module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfCenterClockDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfActualOrdinaryDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentActualCenterIngress
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Original clean-opening half-center exclusion, with no assumed
regular clock ratios. The finite moment chart produces the complete
integral deck and the direct ordinary physical incidence forbids it. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open CubicReads DelayedRatio

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_half_center_impossible (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (T : ValuationSubring K) (x U V : T)
    (hx : (x:K)*g=1) (uvalue : (U:K)=F.t/g) (vvalue : (V:K)=F.u/g)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559) (center : 2*IsLocalRing.residue T V=1) : False := by
  have nx : (x:K)≠0:=by
    intro z
    rw [z,zero_mul] at hx
    exact zero_ne_one hx
  have n2 : (V:K)-2≠0:=by
    intro bad
    have veq : V=2:=Subtype.ext (sub_eq_zero.mp bad)
    rw [veq,map_ofNat] at center
    have h3 : (3:IsLocalRing.ResidueField T)=0:=by linear_combination center
    have e : (3:IsLocalRing.ResidueField T)*344=1+1031:=by norm_num
    rw [h3,zero_mul,hp,add_zero] at e
    exact zero_ne_one e
  obtain ⟨a,b,ea,eb,ra,rb,na,_nb,nd⟩:=clean_front_integral_lift T U orientation hp
  change (a:K)=frontA (U:K) at ea
  change (b:K)=frontB (U:K) at eb
  have ht : g*(U:K)=F.t:=by rw [uvalue,mul_comm,div_mul_cancel₀ _ ng]
  have hv : g*(V:K)=F.u:=by rw [vvalue,mul_comm,div_mul_cancel₀ _ ng]
  have Q : (U:K)^2=1+2*(U:K):=by
    rw [uvalue]
    unfold beta at clean
    linear_combination -clean
  have family:=actual_realized_rear_family F o (F.ends o lo ng hd) (x:K) (U:K) (V:K)
    hx ht hv Q nd
  rw [←ea,←eb] at family
  obtain ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,r5,r6⟩:=
    half_center_clock_deck T x a b V (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5))
      (physicalEdge F (x:K)) (fourthAlpha F (x:K)) (fourthDelta F (x:K)) family
      nx small na hp ra rb center n2
  have last : (A6:K)=(x:K)*physicalSixClocks F 5:=by
    rw [z6]
    change (x:K)-(x:K)*(1-nodes A (F.spine.node 6))=(x:K)*nodes A (F.spine.node 6)
    ring
  exact actual_half_ordinary_deck_impossible F o lo ng hd clean sourceOnly opposite T x U V
    A3 A4 A5 A6 hx uvalue vvalue small hp orientation center z3 z4 z5 last r3 r4 r5 r6

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
