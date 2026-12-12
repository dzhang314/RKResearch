module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38CofactorRearVanish
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalClockSlots
import all RKCert.ReviewedNative.PolynomialFourColumnGuard
import Mathlib.Tactic.Ring

@[expose] public section

/-! In the actual stripped deck the second middle clock (slot 4)
uses only the two front cofactors. Its historical cross pair is
the stock reduced-right pair times g*rearGuard u. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter1Sparse (centerOneRawReducedQ)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (shift_sq)

variable {R : Type*} [CommRing R]

theorem i38_middle_false_front_only (g u v : R) (q s : Fin 4→R)
    (h₀ : q 0=s 0) (h₁ : q 1=s 1) :
    historicalMiddlePair g u v q false=historicalMiddlePair g u v s false := by
  simp only [historicalMiddlePair,Bool.false_eq_true,ite_false,historicalTable,pairTable,
    historicalForms,h₀,h₁]

noncomputable def i38StrippedQPath (G U V : R[X]) (i : Fin 4) : R[X] :=
  (centerOneRawReducedQ G U V i).divX.divX

theorem i38_stripped_front_cofactor_reads [IsDomain R] (G U V : R[X])
    (h₀ : (X:R[X])^2∣archiveRawNormalizedR G U V 0)
    (h₁ : (X:R[X])^2∣archiveRawNormalizedR G U V 1) :
    i38StrippedQPath G U V 0=i38ShiftedRawR G U V 0 ∧
    i38StrippedQPath G U V 1=
      G*rearGuard U*i38ShiftedRawR G U V 1+cut G U*i38ShiftedRawR G U V 0 := by
  let r:=archiveRawNormalizedR G U V
  let s:=i38ShiftedRawR G U V
  have z₀ : r 0=(X:R[X])^2*s 0 := shift_sq _ h₀
  have z₁ : r 1=(X:R[X])^2*s 1 := shift_sq _ h₁
  let t:=G*rearGuard U*s 1+cut G U*s 0
  have e : centerOneRawReducedQ G U V 1=(X:R[X])^2*t := by
    change G*rearGuard U*r 1+cut G U*r 0=_
    rw [z₀,z₁]
    dsimp only [t]
    ring
  have f : centerOneRawReducedQ G U V 1=(X:R[X])^2*i38StrippedQPath G U V 1 :=
    shift_sq _ ⟨t,e⟩
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (f.symm.trans e)⟩

theorem i38_stripped_fourth_middle_read [IsDomain R] (G U V : R[X])
    (h₀ : (X:R[X])^2∣archiveRawNormalizedR G U V 0)
    (h₁ : (X:R[X])^2∣archiveRawNormalizedR G U V 1) :
    historicalSixPairs G U V (i38StrippedQPath G U V) 4=
      archiveScalePair (G*rearGuard U) (reducedMiddle G U V (i38ShiftedRawR G U V) false) := by
  let s:=i38ShiftedRawR G U V
  let q:=i38StrippedQPath G U V
  let Q:=reducedCofactors G U V s
  obtain ⟨a,b⟩:=i38_stripped_front_cofactor_reads G U V h₀ h₁
  have a' : q 0=Q 0 := a
  have b' : q 1=Q 1 := b
  change historicalMiddlePair G U V q false=_
  rw [i38_middle_false_front_only G U V q Q a' b',historical_middle_pair_read]
  simpa only [Q,Bool.false_eq_true,ite_false] using cofactor_middle_reduced G U V s false

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
