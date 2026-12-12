module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ParameterRowScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenterRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! Stock parameter minor versus the actual center-one omitted minor.
Only the already-identified ordinary row scales are multiplied. In
particular R0 is retained in the product, not cancelled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Suffix (omitThree omit_three_eq ordinaryPair)

variable {R : Type*} [CommRing R]

def ordinaryParameterMinor (g u v : R) (p : Fin 6→Pair R) (rho : Pair R) : R :=
  incidenceDet (fun i=>archiveParameterRow g v (archiveCleanForwardNumerator u) (2+4*u)
    p rho (omitThree i))

private theorem ordinary_parameter_minor_common_scale (g u v h : R)
    (p : Fin 6→Pair R) (rho : Pair R) :
    ordinaryParameterMinor g u v (archiveRescaleDeck h p) (archiveScalePair h rho)=
      h^16*ordinaryParameterMinor g u v p rho := by
  have h16 : archiveMinorGuardPower (3:Fin 4)=16 := rfl
  simpa only [ordinaryParameterMinor,omit_three_eq,h16] using
    archive_parameter_guard_minor g v h (archiveCleanForwardNumerator u) (2+4*u) p rho (3:Fin 4)

private theorem ordinary_parameter_minor_rear_slots_scale (g u v s t : R)
    (p : Fin 6→Pair R) (rho rho' : Pair R) :
    ordinaryParameterMinor g u v (rearScaledDeck s t p) rho'=
      (s*t)^3*ordinaryParameterMinor g u v p rho := by
  let a:=archiveCleanForwardNumerator u
  let ε:=2+4*u
  have rows :
      (fun i=>archiveParameterRow g v a ε (rearScaledDeck s t p) rho' (omitThree i))=
        (fun i k=>(s*t)*archiveParameterRow g v a ε p rho (omitThree i) k) :=
    funext (fun i=>ordinary_parameter_rear_slots_scale g v s t a ε p rho rho' i)
  change incidenceDet (fun i=>archiveParameterRow g v a ε (rearScaledDeck s t p) rho' (omitThree i))=
    (s*t)^3*incidenceDet (fun i=>archiveParameterRow g v a ε p rho (omitThree i))
  rw [rows,incidenceDet_row_scale]
  ring

private theorem raw_deck_rear_scale (g u v : R) :
    archiveCofactorDeck g u v (reducedCofactors g u v (archiveRawNormalizedR g u v))=
      rearScaledDeck (g*rearGuard v) (g*rearGuard u) (archiveRawReducedDeck g u v) := by
  unfold archiveRawReducedDeck rearScaledDeck rearSlotWeights
  exact cofactor_deck_reduced g u v (archiveRawNormalizedR g u v)

private theorem raw_divided_minor_center_one (g u v : R) :
    incidenceDet (fun i=>archiveRawDividedRow g u v (omitThree i))=
      (verticalFactor (1:Fin 3) v)^3*archiveCenterMinor 1 g u v ((3:Fin 4).succAbove) := by
  have rows : (fun i=>archiveRawDividedRow g u v (omitThree i))=
      (fun i k=>verticalFactor (1:Fin 3) v*archiveRawCenterRow 1 g u v (omitThree i) k) :=
    funext (fun i=>funext (fun k=>archive_raw_center_factor 1 g u v (omitThree i) k))
  rw [rows,incidenceDet_row_scale,omit_three_eq]
  unfold archiveCenterMinor
  ring

private theorem ordinary_parameter_minor_raw_scale (g u v : R) :
    ordinaryParameterMinor g u v (archiveRawReducedDeck g u v) (archiveRawReducedRho g u v)=
      (g^3*archiveRawNormalizedR g u v 0)*(archiveBeta v)^2*
        ((verticalFactor (1:Fin 3) v)^3*archiveCenterMinor 1 g u v ((3:Fin 4).succAbove)) := by
  let p:=archiveRawReducedDeck g u v
  let rho:=archiveRawReducedRho g u v
  let a:=archiveCleanForwardNumerator u
  let ε:=2+4*u
  let w : Fin 3→R := fun i=>g*(ordinaryPair p i).z
  have wp : w 0*w 1*w 2=g^3*archiveRawNormalizedR g u v 0 := by
    change (g*1)*(g*1)*(g*archiveRawNormalizedR g u v 0)=_
    ring
  have cp : archiveDividedColumnScale v 0*archiveDividedColumnScale v 1*
      archiveDividedColumnScale v 2=(archiveBeta v)^2 := by
    change 1*archiveBeta v*archiveBeta v=_
    ring
  have rows : (fun i=>archiveParameterRow g v a ε p rho (omitThree i))=
      (fun i k=>w i*(archiveDividedColumnScale v k*archiveRawDividedRow g u v (omitThree i) k)) :=
    funext (fun i=>ordinary_parameter_to_divided g v a ε p rho i)
  change incidenceDet (fun i=>archiveParameterRow g v a ε p rho (omitThree i))=_
  rw [rows,incidenceDet_row_column_scale,wp,cp,raw_divided_minor_center_one]

theorem center_one_parameter_minor_product (g u v h : R) :
    let r:=archiveRawNormalizedR g u v
    let q:=reducedCofactors g u v r
    ordinaryParameterMinor g u v (archiveCofactorDeck g u v (fun i=>h*q i))
      (archiveCofactorFifth g u v (fun i=>h*q i))=
      h^16*g^9*(archiveBeta v)^2*(rearGuard u)^3*(rearGuard v)^3*(verticalFactor (1:Fin 3) v)^3*
        (r 0*archiveCenterMinor 1 g u v ((3:Fin 4).succAbove)) := by
  let q:=reducedCofactors g u v (archiveRawNormalizedR g u v)
  change ordinaryParameterMinor g u v (archiveCofactorDeck g u v (fun i=>h*q i))
    (archiveCofactorFifth g u v (fun i=>h*q i))=_
  rw [archive_cofactor_deck_scale,archive_cofactor_fifth_scale,ordinary_parameter_minor_common_scale]
  have deck : archiveCofactorDeck g u v q=
      rearScaledDeck (g*rearGuard v) (g*rearGuard u) (archiveRawReducedDeck g u v) :=
    raw_deck_rear_scale g u v
  rw [deck,ordinary_parameter_minor_rear_slots_scale g u v (g*rearGuard v) (g*rearGuard u)
    (archiveRawReducedDeck g u v) (archiveRawReducedRho g u v),
    ordinary_parameter_minor_raw_scale]
  ring

theorem center_one_parameter_minor_puncture_product (g u v h : R) :
    let r:=archiveRawNormalizedR g u v
    let q:=reducedCofactors g u v r
    ordinaryParameterMinor g u v (archiveCofactorDeck g u v (fun i=>h*q i))
      (archiveCofactorFifth g u v (fun i=>h*q i))=
      (v-1)^12*(h^16*g^9*(archiveBeta v)^2*(rearGuard u)^3*(verticalRest (1:Fin 3) v)^3)*
        (r 0*archiveCenterMinor 1 g u v ((3:Fin 4).succAbove)) := by
  let r:=archiveRawNormalizedR g u v
  let q:=reducedCofactors g u v r
  change ordinaryParameterMinor g u v (archiveCofactorDeck g u v (fun i=>h*q i))
    (archiveCofactorFifth g u v (fun i=>h*q i))=_
  have vf : verticalFactor (1:Fin 3) v=(v-1)^2 := rfl
  have vg : rearGuard v=(v-1)^2*verticalRest (1:Fin 3) v := by
    rw [←vf]
    exact rear_guard_center_split 1 v
  rw [center_one_parameter_minor_product,vg,vf]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
