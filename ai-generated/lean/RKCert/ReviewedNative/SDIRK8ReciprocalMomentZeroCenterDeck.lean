module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryFamily
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalOrdinary
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericOrdinary
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericClockDeck

@[expose] public section

/-! Complete zero-center dispatcher: both exceptional quadratics
and the nonexceptional degree-eight factor are excluded by the
same literal ordinary incidence family, with principal-power
cancellation only on earned unit factors. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4 ZeroGuards

variable {K : Type*} [Field K] [CharZero K]

theorem zero_center_impossible_of_deck (T : ValuationSubring K) (x U V a b : T)
    (c4 c5 edge alpha delta : K)
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (deck : RealizedOrdinaryDeckFamily T x U V c4 c5 alpha delta)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (a0 : IsLocalRing.residue T a=360) (b0 : IsLocalRing.residue T b=228)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orientation : IsLocalRing.residue T U=559)
    (clean : U^2=1+2*U) (front : a*(2+6*U)=2-4*U)
    (center : IsLocalRing.residue T V=0) (nv : (V:K)≠0) : False := by
  let ρ:=IsLocalRing.residue T
  obtain ⟨W,t,Q,J,D,wval,tval,qval,jval,relation,q0,h,rh,rz,lam,nu,root⟩:=
    zero_lifted_chart T x a b V c4 c5 edge alpha delta family nx small na hp center nv
  rcases mul_eq_zero.mp root with ab|generic
  · rcases mul_eq_zero.mp ab with A|B
    · obtain ⟨A3,A4,A5,A6,H,z3,z4,z5,z6,r3,r4,r5,r6,Hfit,H0,mass⟩:=
        zero_A_clock_deck T x a b V W t Q J c4 c5 edge alpha delta D family nx small na a0 hp center
          wval tval qval jval relation q0 h rh rz lam nu A
      let d:=liftedOrdinaryDeck U A3 A4 A5 A6
      have van:=deck A3 A4 A5 A6 z3 z4 z5 z6
      exact zero_A_ordinary_deck_impossible T x U V t Q H D.h d nx small hp orientation center
        tval qval h Hfit mass H0 (lifted_ordinary_first T U A3 A4 A5 A6)
        (lifted_ordinary_second T U A3 A4 A5 A6) r3 r4 r5 r6 van
    · obtain ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,r5,r6,plus,mass⟩:=
        zero_B_clock_deck T x a b V W t Q J c4 c5 edge alpha delta D family nx small na a0 b0 hp center
          wval tval qval jval relation q0 h rh rz lam nu B
      let d:=liftedOrdinaryDeck U A3 A4 A5 A6
      have van:=deck A3 A4 A5 A6 z3 z4 z5 z6
      exact zero_B_ordinary_deck_impossible T x U V t Q D.h d nx small hp orientation center
        tval qval h mass (lifted_ordinary_first T U A3 A4 A5 A6)
        (lifted_ordinary_second T U A3 A4 A5 A6) r3 r4 r5 r6 plus van
  · have vfit : V=x*W:=by
      apply Subtype.ext
      change (V:K)=(x:K)*(W:K)
      rw [wval,zeroW,mul_comm (x:K),div_mul_cancel₀ _ nx]
    have t0 : 2*ρ t=(ρ W)^2:=
      (zero_lifted_residue_heads T x a b W t Q J alpha D small relation q0 h rh rz).1
    obtain ⟨L,A3,A4,A5,A6,z3,z4,z5,z6,a3,r4,r5,r6,plus,lfit⟩:=
      zero_generic_clock_deck T x a b V W t Q J c4 c5 edge alpha delta D family nx small na hp center
        tval qval relation q0 h rh rz lam nu generic
    let d:=liftedOrdinaryDeck U A3 A4 A5 A6
    have van:=deck A3 A4 A5 A6 z3 z4 z5 z6
    exact zero_generic_ordinary_deck_impossible T x U V W t Q a L d nx small hp orientation clean front na
      vfit tval qval t0 q0 generic lfit rfl rfl a3 r4 r5 r6 plus van

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
