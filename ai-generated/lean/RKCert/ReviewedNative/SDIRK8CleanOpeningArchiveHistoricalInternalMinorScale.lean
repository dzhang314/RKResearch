module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalOrdinaryRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalExactFits
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ParameterMinorProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The internal historical I3 uses the forward numerator scaled
by 2u² relative to the rational forward. Relative to the stock clean
numerator its scale is u². The historical common cofactor content
and this forward scale are retained in a cleared product identity. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open ArchiveQ0.ExteriorPencil.ConstantColumns (polynomialQuotient)
open VerticalCenter1Sparse (ordinaryParameterMinor center_one_parameter_minor_puncture_product)
open VerticalCenter2Suffix (omitThree omit_three_eq)

variable {R : Type*} [CommRing R]

def historicalInternalForward (u : R) : Fin 3→R := ![(1+u)*(1+2*u),-2-3*u,1]

def historicalInternalEpsilon (u : R) : R := 12*u^2-2

theorem historical_internal_forward_scale (u : R) (clean : u^2=1+2*u) :
    historicalInternalForward u=(fun j=>u^2*archiveCleanForwardNumerator u j) ∧
      historicalInternalEpsilon u=u^2*(2+4*u) := by
  constructor
  · funext i
    fin_cases i
    · change (1+u)*(1+2*u)=u^2*(1+u)
      rw [←clean]
      ring
    · change -2-3*u=u^2*(u-4)
      linear_combination -(u-2)*clean
    · change (1:R)=u^2*(5-2*u)
      linear_combination (2*u-1)*clean
  · unfold historicalInternalEpsilon
    linear_combination (-2)*(2*u-1)*clean

noncomputable def historicalInternalMinor (g u v : R) (q : Fin 4→R) : R :=
  incidenceDet (fun i=>historicalOrdinaryRow g v (historicalInternalForward u)
    (historicalInternalEpsilon u) (historicalSixPairs g u v q) i)

theorem historical_internal_minor_scale (g u v : R) (q : Fin 4→R)
    (clean : u^2=1+2*u) :
    historicalInternalMinor g u v q=
      u^6*ordinaryParameterMinor g u v (archiveCofactorDeck g u v q) (archiveCofactorFifth g u v q) := by
  let p:=historicalSixPairs g u v q
  let rho:=historicalFifthData g u v q
  let a:=archiveCleanForwardNumerator u
  let ε:=2+4*u
  obtain ⟨forward,eps⟩:=historical_internal_forward_scale u clean
  have rows :
      (fun i=>historicalOrdinaryRow g v (historicalInternalForward u) (historicalInternalEpsilon u) p i)=
        (fun i k=>u^2*archiveParameterRow g v a ε p rho (omitThree i) k) := by
    funext i
    rw [historical_ordinary_row_read g v (historicalInternalForward u) (historicalInternalEpsilon u)
      p rho i,forward,eps]
    exact archive_parameter_forward_scale g v (u^2) a ε p rho (omitThree i)
  change incidenceDet (fun i=>historicalOrdinaryRow g v (historicalInternalForward u)
    (historicalInternalEpsilon u) p i)=_
  rw [rows,incidenceDet_row_scale]
  have pd : p=archiveCofactorDeck g u v q := historical_six_pairs_read g u v q
  have pr : rho=archiveCofactorFifth g u v q := historical_fifth_data_read g u v q
  rw [pd,pr]
  change (u^2*u^2*u^2)*ordinaryParameterMinor g u v (archiveCofactorDeck g u v q)
    (archiveCofactorFifth g u v q)=_
  ring

/-- Fit the historical q in the coefficient domain first. This
cleared identity introduces no inverse or any condition on R0. -/
theorem historical_internal_minor_puncture_product [IsDomain R] (g u v χ : R) (q : Fin 4→R)
    (clean : u^2=1+2*u) (guard : g^2*rearGuard u*rearGuard v≠0)
    (fit : ∀i,historicalRawCofactors g u v i=historicalGuard g u v*(χ*q i)) :
    (g^2*χ)^16*historicalInternalMinor g u v q=
      u^6*((v-1)^12*(g^9*(archiveBeta v)^2*(rearGuard u)^3*(verticalRest (1:Fin 3) v)^3)*
        (archiveRawNormalizedR g u v 0*archiveCenterMinor 1 g u v ((3:Fin 4).succAbove))) := by
  let r:=archiveRawNormalizedR g u v
  let qRaw:=reducedCofactors g u v r
  let h:=g^2*χ
  let p:=archiveCofactorDeck g u v q
  let rho:=archiveCofactorFifth g u v q
  let main:=(v-1)^12*(g^9*(archiveBeta v)^2*(rearGuard u)^3*(verticalRest (1:Fin 3) v)^3)*
    (r 0*archiveCenterMinor 1 g u v ((3:Fin 4).succAbove))
  have rt : qRaw=fun i=>h*q i := by
    have read:=historical_reduced_cofactor_read g u v χ q guard fit
    change qRaw=(fun i=>g^2*(χ*q i)) at read
    rw [read]
    funext i
    exact (mul_assoc (g^2) χ (q i)).symm
  have stock : ordinaryParameterMinor g u v (archiveCofactorDeck g u v qRaw)
      (archiveCofactorFifth g u v qRaw)=main := by
    simpa only [one_mul,one_pow,r,qRaw,main] using center_one_parameter_minor_puncture_product g u v (1:R)
  have scaled : ordinaryParameterMinor g u v (archiveCofactorDeck g u v qRaw)
      (archiveCofactorFifth g u v qRaw)=h^16*ordinaryParameterMinor g u v p rho := by
    rw [rt,archive_cofactor_deck_scale,archive_cofactor_fifth_scale]
    have hp : archiveMinorGuardPower (3:Fin 4)=16 := rfl
    simpa only [ordinaryParameterMinor,omit_three_eq,p,rho,hp] using
      archive_parameter_guard_minor g v h (archiveCleanForwardNumerator u) (2+4*u) p rho (3:Fin 4)
  change h^16*historicalInternalMinor g u v q=u^6*main
  rw [historical_internal_minor_scale g u v q clean]
  change h^16*(u^6*ordinaryParameterMinor g u v p rho)=_
  calc
    _=u^6*(h^16*ordinaryParameterMinor g u v p rho) := by ring
    _=_ := by rw [←scaled,stock]

/-- This is the content-free historical minor on the certified
canonical quotient. The formal guard is paid by the clean U and V=1+Y,
not introduced as an assumption on a specialized tableau. -/
theorem canonical_historical_internal_center_one_product [IsDomain R] [CharZero R] (u : R)
    (clean : u^2=1+2*u) :
    let uY : R[X]:=C u
    let vY : R[X]:=1+X
    let U : Polynomial (Polynomial R):=C uY
    let V : Polynomial (Polynomial R):=C vY
    let g : Polynomial (Polynomial R):=X
    let q:=polynomialQuotient uY vY
    (g^2)^16*historicalInternalMinor g U V q=
      U^6*((V-1)^12*(g^9*(archiveBeta V)^2*(rearGuard U)^3*(verticalRest (1:Fin 3) V)^3)*
        (archiveRawNormalizedR g U V 0*archiveCenterMinor 1 g U V ((3:Fin 4).succAbove))) := by
  let uY : R[X]:=C u
  let vY : R[X]:=1+X
  let U : Polynomial (Polynomial R):=C uY
  let V : Polynomial (Polynomial R):=C vY
  let g : Polynomial (Polynomial R):=X
  let q:=polynomialQuotient uY vY
  let f : R→+*Polynomial (Polynomial R) := C.comp C
  have cleanU : U^2=1+2*U := by
    simpa only [f,RingHom.comp_apply,map_pow,map_add,map_one,map_mul,map_ofNat,U,uY] using
      congrArg f clean
  obtain ⟨guard,fit,_⟩:=canonical_center_one_formal_fits u clean
  have withOne (i : Fin 4) :
      historicalRawCofactors g U V i=historicalGuard g U V*(1*q i) := by
    simpa only [one_mul] using fit i
  simpa only [mul_one] using historical_internal_minor_puncture_product g U V 1 q
    cleanU guard withOne

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
