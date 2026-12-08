module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroAClockDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBClockDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroOrdinaryResidue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Both exceptional zero factors contradict the same literal ordinary
six-clock minor. The A case cancels an earned x³ common determinant
factor; the B case is an ordinary residue determinant with unit rows. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem zero_A_ordinary_deck_impossible (T : ValuationSubring K) (x U V t Q H : T)
    (h : Head4 T) (d : Fin 6→T) (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=0)
    (tval : (t:K)=zeroT (x:K) (V:K)) (qval : (Q:K)=zeroQ (x:K) (V:K))
    (heq : h=zeroHead t Q) (fit : h.eval 0=x*H) (mass : (h.map (IsLocalRing.residue T)).eval 1≠0)
    (H0 : IsLocalRing.residue T H=2*(h.map (IsLocalRing.residue T)).eval 1)
    (r0 : IsLocalRing.residue T (d 0)=1+IsLocalRing.residue T U)
    (r1 : IsLocalRing.residue T (d 1)=1+2*IsLocalRing.residue T U)
    (r2 : IsLocalRing.residue T (d 2)=921) (r3 : IsLocalRing.residue T (d 3)=2)
    (r4 : IsLocalRing.residue T (d 4)=1) (r5 : IsLocalRing.residue T (d 5)=1)
    (van : ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(d j:K))=0) : False := by
  let ρ:=IsLocalRing.residue T
  let a:=fun j : Fin 6=>ρ (d j)
  have norm : scaleHead (2*headP2 (V:K)*(x:K)^2)⁻¹ (signedHead (x:K) (V:K))=h.map T.subtype:=by
    rw [heq]
    exact zero_normalized_head_map T x V t Q nx center hp tval qval
  have nxT : x≠0:=by intro gone;exact nx (by rw [gone];rfl)
  have z:=ordinary_divided_head_reduction_zero T.subtype ρ (fun _ _ e=>Subtype.ext e)
    x U V d h H ((2*headP2 (V:K)*(x:K)^2)⁻¹) norm van nxT fit
  change ordinaryHeadMinorDiv (ρ x) (ρ U) (ρ V) a (h.map ρ) (ρ H)=0 at z
  rw [small,center] at z
  exact zero_A_divided_deck_ne (ρ U) a (h.map ρ) (ρ H) hp orientation r0 r1 r2 r3 r4 r5 mass H0 z

theorem zero_B_ordinary_deck_impossible (T : ValuationSubring K) (x U V t Q : T)
    (h : Head4 T) (d : Fin 6→T) (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=0)
    (tval : (t:K)=zeroT (x:K) (V:K)) (qval : (Q:K)=zeroQ (x:K) (V:K))
    (heq : h=zeroHead t Q) (mass : (h.map (IsLocalRing.residue T)).eval 0≠0)
    (r0 : IsLocalRing.residue T (d 0)=1+IsLocalRing.residue T U)
    (r1 : IsLocalRing.residue T (d 1)=1+2*IsLocalRing.residue T U)
    (r2 : IsLocalRing.residue T (d 2)=2) (r3 : IsLocalRing.residue T (d 3)≠0)
    (r4 : IsLocalRing.residue T (d 4)≠0) (r5 : IsLocalRing.residue T (d 5)≠0)
    (plus : 3+IsLocalRing.residue T (d 5)≠0)
    (van : ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(d j:K))=0) : False := by
  let ρ:=IsLocalRing.residue T
  let a:=fun j : Fin 6=>ρ (d j)
  have norm : scaleHead (2*headP2 (V:K)*(x:K)^2)⁻¹ (signedHead (x:K) (V:K))=h.map T.subtype:=by
    rw [heq]
    exact zero_normalized_head_map T x V t Q nx center hp tval qval
  have z:=ordinary_head_normalization_zero T.subtype ρ (fun _ _ e=>Subtype.ext e)
    x U V d h ((2*headP2 (V:K)*(x:K)^2)⁻¹) norm van
  change ordinaryHeadMinor (ρ x) (ρ U) (ρ V) a (h.map ρ)=0 at z
  rw [small,center] at z
  have allLive (i : Fin 6) : a i≠0:=by
    fin_cases i
    · change ρ (d 0)≠0
      rw [r0,orientation]
      exact zero_exception_constant_ne hp _ 753 409 (by norm_num)
    · change ρ (d 1)≠0
      rw [r1,orientation]
      exact zero_exception_constant_ne hp _ 949 1030 (by norm_num)
    · change ρ (d 2)≠0
      rw [r2]
      exact residue_two_ne hp
    · exact r3
    · exact r4
    · exact r5
  exact zero_ordinary_head_deck_ne (ρ U) a (h.map ρ) hp orientation r0 r1 (Or.inl r2) plus allLive mass z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
