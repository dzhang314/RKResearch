module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FirstRearMix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ShortQuotient
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ShiftedFrontPair
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal second middle clock has two copies of X. This
uses the actual gate through degree four and the actual live
rear cofactor in the first-order quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model (rawGate)

variable {R : Type*} [CommRing R] [IsDomain R]

theorem i38_raw_r2_constant_read (G V : R[X]) (a u : R)
    (g₀ : G.coeff 0=a) (v₀ : V.coeff 0=1) :
    (archiveRawNormalizedR G (C u) V 2).coeff 0=archiveRawNormalizedR a u (1:R) 2 := by
  have e:=archive_raw_normalized_R_map (evalRingHom (0:R)) G (C u) V 2
  change (archiveRawNormalizedR G (C u) V 2).eval 0=
    archiveRawNormalizedR (G.eval 0) ((C u).eval 0) (V.eval 0) 2 at e
  rw [←coeff_zero_eq_eval_zero (archiveRawNormalizedR G (C u) V 2),
    ←coeff_zero_eq_eval_zero G,←coeff_zero_eq_eval_zero V,eval_C,g₀,v₀] at e
  exact e

theorem i38_stripped_fourth_middle_Xsq (G U V : R[X])
    (gUnit : IsUnit (G.coeff 0)) (two : IsUnit (2:R)) (v₀ : V.coeff 0=1)
    (rUnit : IsUnit ((archiveRawNormalizedR G U V 2).coeff 0))
    (h₀ : (X:R[X])^2∣archiveRawNormalizedR G U V 0)
    (h₁ : (X:R[X])^2∣archiveRawNormalizedR G U V 1)
    (gate : (X:R[X])^5∣rawGate G U V) :
    let p:=historicalSixPairs G U V (i38StrippedQPath G U V)
    (X:R[X])^2∣(p 4).x ∧ (X:R[X])^2∣(p 4).z := by
  let f:=i38SecondMap R
  let y:=f V-1
  let s:=i38ShiftedRawR G U V
  let p:=historicalSixPairs G U V (i38StrippedQPath G U V)
  have sq : (f (X:R[X]))^2=0 := i38_second_map_square
  have nil : y^2=0 := by
    have e:=i38_first_map_delta_nil f sq V
    simpa only [y,v₀,C_1,map_sub,map_one] using e
  have vread : f V=1+y := by dsimp only [y]; ring
  have Gunit : IsUnit (f G) := i38_first_map_unit_of_constant f sq G gUnit
  have two' : IsUnit (2:I38SecondQuotient R) := by
    simpa only [map_ofNat] using ((two.map (C : R→+*R[X])).map f)
  have live : IsUnit (archiveRawNormalizedR (f G) (f U) (f V) 2) := by
    rw [←archive_raw_normalized_R_map]
    exact i38_first_map_unit_of_constant f sq _ rUnit
  have Yzero:=i38_raw_front_wedge_vanishes_in_short_quotient f sq G U V h₀ h₁ gate live
  rw [vread] at Yzero
  have xz:=i38_first_reduced_right_read_zero (f G) (f U) y nil Gunit two'
    (fun i=>f (s i)) .clock Yzero
  have zz:=i38_first_reduced_right_read_zero (f G) (f U) y nil Gunit two'
    (fun i=>f (s i)) .mass Yzero
  change reducedRightRead (f G) (f U) (1+y) (fun i=>f (s i)) [some 0]=0 at xz
  change reducedRightRead (f G) (f U) (1+y) (fun i=>f (s i)) []=0 at zz
  have e:=reduced_middle_map f G U V s false
  have ex:=congrArg Pair.x e
  have ez:=congrArg Pair.z e
  simp only [archiveMapPair,reducedMiddle,vread,xz] at ex
  simp only [archiveMapPair,reducedMiddle,vread,zz] at ez
  have p₄ : p 4=archiveScalePair (G*rearGuard U) (reducedMiddle G U V s false) :=
    i38_stripped_fourth_middle_read G U V h₀ h₁
  constructor
  · apply (i38_second_map_zero_iff (p 4).x).mp
    change f (p 4).x=0
    rw [p₄]
    simp only [archiveScalePair,reducedMiddle,map_mul,ex,mul_zero]
  · apply (i38_second_map_zero_iff (p 4).z).mp
    change f (p 4).z=0
    rw [p₄]
    simp only [archiveScalePair,reducedMiddle,map_mul,ez,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
