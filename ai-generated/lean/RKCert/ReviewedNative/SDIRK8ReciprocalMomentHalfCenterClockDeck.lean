module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearClockDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfNonlinearClockDeck

@[expose] public section

/-! The complete half-center clock deck, including every residue
extension. The sole split is the linear-root equality, not a list
of elements of the prime residue field. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K] [CharZero K]

theorem half_center_clock_deck (T : ValuationSubring K) (x a b V : T)
    (c4 c5 edge alpha delta : K)
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (a0 : IsLocalRing.residue T a=360) (b0 : IsLocalRing.residue T b=228)
    (center : 2*IsLocalRing.residue T V=1) (n2 : (V:K)-2≠0) :
    ∃ A3 A4 A5 A6 : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      (IsLocalRing.residue T A3=1 ∨ IsLocalRing.residue T A3=2) ∧
      IsLocalRing.residue T A4≠0 ∧ IsLocalRing.residue T A5= -1 ∧ IsLocalRing.residue T A6= -1 := by
  obtain ⟨W,D,wval,hm,rm,rz,lam,nu,h0,rh0,_root⟩:=
    half_lifted_chart T x a b V c4 c5 edge alpha delta family nx small na hp center n2
  by_cases linear : 2*IsLocalRing.residue T W=1
  · obtain ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,r5,r6⟩:=
      half_linear_clock_deck T x a b V W c4 c5 edge alpha delta D family
        nx small na hp a0 b0 center linear wval hm rm rz lam nu h0 rh0
    exact ⟨A3,A4,A5,A6,z3,z4,z5,z6,Or.inr r3,r4,r5,r6⟩
  · obtain ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,r5,r6⟩:=
      half_nonlinear_clock_deck T x a b V W c4 c5 edge alpha delta D family
        nx small na hp center linear wval hm rm rz lam nu h0 rh0
    exact ⟨A3,A4,A5,A6,z3,z4,z5,z6,Or.inl r3,
      fun z=>one_ne_zero (r4.symm.trans z),r5,r6⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
