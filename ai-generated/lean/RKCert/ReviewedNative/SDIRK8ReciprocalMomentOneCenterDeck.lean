module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryFamily
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLinearOrdinary
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneNonlinearOrdinary

@[expose] public section

/-! The complete one-center dispatcher. Both factors of the actual
residue cubic have now paid clock decks and independently contradict
the same ordinary incidence family. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem one_center_impossible_of_deck (T : ValuationSubring K) (x U V a b : T)
    (c4 c5 edge alpha delta : K)
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (deck : RealizedOrdinaryDeckFamily T x U V c4 c5 alpha delta)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (a0 : IsLocalRing.residue T a=360)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=1) (n1 : (V:K)-1≠0) (n2 : (V:K)-2≠0) : False := by
  let ρ:=IsLocalRing.residue T
  obtain ⟨W,Q,t,C,D,wval,qval,_tval,relation,tp,h,rh,rz,lam,nu,root⟩:=
    one_lifted_chart T x a b V c4 c5 edge alpha delta family nx small na hp center n1 n2
  rcases mul_eq_zero.mp root with linear|quadratic
  · obtain ⟨A3,A4,A5,A6,H,J,z3,z4,z5,z6,r3,r4,r5,r6,hH,hJ,near⟩:=
      one_linear_clock_deck T x a b V W Q t C c4 c5 edge alpha delta D family
        nx small na a0 hp center n1 n2 wval qval relation tp h rh rz lam nu linear
    let d:=liftedOrdinaryDeck U A3 A4 A5 A6
    have van:=deck A3 A4 A5 A6 z3 z4 z5 z6
    exact one_linear_ordinary_deck_impossible T x U V W Q t C H J d nx small hp orientation center
      wval qval relation tp hH hJ near linear (lifted_ordinary_first T U A3 A4 A5 A6)
      (lifted_ordinary_second T U A3 A4 A5 A6) r3 r4 r5 r6 van
  · have r : (8*ρ W+4)^2=5:=sub_eq_zero.mp quadratic
    obtain ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,r5,r6⟩:=
      one_nonlinear_clock_deck T x a b V W Q t C c4 c5 edge alpha delta D family
        nx small na hp center n1 n2 wval qval relation tp h rh rz lam nu r
    let d:=liftedOrdinaryDeck U A3 A4 A5 A6
    have van:=deck A3 A4 A5 A6 z3 z4 z5 z6
    have q0 : ρ Q=0:=(one_lifted_residue_heads T x a b W Q t C alpha D small relation tp h rh rz).1
    exact one_nonlinear_ordinary_deck_impossible T x U V W Q d nx small hp orientation center wval qval q0 r
      (lifted_ordinary_first T U A3 A4 A5 A6) (lifted_ordinary_second T U A3 A4 A5 A6)
      r3 r4 r5 r6 van

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
