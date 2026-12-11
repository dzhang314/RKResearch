module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableInterpolation
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedPhysical
public import RKCert.ReviewedNative.IntegerPackedExprEquality
public import RKCert.ReviewedNative.SegreCircuit
import Mathlib.Tactic.FinCases

@[expose] public section

/-! A bounded first checkpoint for the actual center-two incidence.
The literal normalized R₂ is read from three already paid columns.
The check is an exact integer carry, independent of the degree-27
complement and without computing any incidence row or minor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
open SmallProjectiveCubicCut
open NormalizedTable Int
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

def coefficientCol (i : Fin 4) : Segre.Col ZP :=
  ⟨candidateCoeffs i 0,candidateCoeffs i 1,candidateCoeffs i 2⟩

def coefficientDet (a b c : Fin 4) : Expr :=
  Graded.IntegralWord.Delayed.Sections.detE (coefficientCol a) (coefficientCol b) (coefficientCol c)

def rawRExpr : Fin 4 → Expr :=
  ![coefficientDet 1 2 3,.coeff (-1) (coefficientDet 0 2 3),
    coefficientDet 0 1 3,.coeff (-1) (coefficientDet 0 1 2)]

section Ring
variable {S : Type*} [CommRing S]

private def readCol (g : S) (a : Segre.Col ZP) : Segre.Col S :=
  ⟨IntegerPolyRootReplay.eval a.a g,IntegerPolyRootReplay.eval a.b g,IntegerPolyRootReplay.eval a.c g⟩

omit [CommRing S] in
private theorem col_ext (a b : Segre.Col S) (ha : a.a=b.a) (hb : a.b=b.b) (hc : a.c=b.c) :
    a=b := by
  cases a
  cases b
  simp_all

private theorem normalized_col_read (f : PointField→+*S) (g : S) (i : Fin 4) :
    normalized g (559:S) (2:S) i=readCol g (coefficientCol i) :=
  col_ext _ _ (normalized_entry_read f g i 0) (normalized_entry_read f g i 1)
    (normalized_entry_read f g i 2)

theorem raw_R_expr_read (f : PointField→+*S) (g : S) (i : Fin 4) :
    archiveRawNormalizedR g (559:S) (2:S) i=Packing.read g (rawRExpr i) := by
  change cofactors (normalized g (559:S) (2:S)) i=_
  rw [show normalized g (559:S) (2:S)=fun j=>readCol g (coefficientCol j) from
      funext (normalized_col_read f g)]
  fin_cases i
  · rfl
  · change -Segre.det (readCol g (coefficientCol 0)) (readCol g (coefficientCol 2))
      (readCol g (coefficientCol 3))=(((-1:ℤ):S))*Segre.det (readCol g (coefficientCol 0))
        (readCol g (coefficientCol 2)) (readCol g (coefficientCol 3))
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
  · rfl
  · change -Segre.det (readCol g (coefficientCol 0)) (readCol g (coefficientCol 1))
      (readCol g (coefficientCol 2))=(((-1:ℤ):S))*Segre.det (readCol g (coefficientCol 0))
        (readCol g (coefficientCol 1)) (readCol g (coefficientCol 2))
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul]

theorem prime_int_zero (f : PointField→+*S) : ((1031:ℤ):S)=0 := by
  have h:=(map_ofNat f 1031).symm
  rw [show (1031:PointField)=0 from ZMod.natCast_self 1031,map_zero] at h
  simpa only [Int.cast_ofNat] using h

def r2Residue : ZP := [0,0,0,0,0,0,0,198,145,747,625,135,191,502,1027,481,525,124,816,433,726,743,855,841,555,935]
private def r2Carry : ZP := [0,0,0,0,0,0,61860,21906,-150717,-223063,74931,-15855,-539510,-194623,819120,-362260,83773,89448,-659186,-1001930,-445758,-863074,-450148,-1027140,-274925,-897876,-1110092,-776559,-242285]

private theorem checked_r2 :
    equalCheck 281474976710656 (rawRExpr 2) (.plus (.atom r2Residue) (.coeff 1031 (.atom r2Carry)))=true := by
  decide

/-- The physical raw cofactor used by the rear defect has these
coefficients already in characteristic 1031, without h₂(x)=0. -/
theorem actual_raw_R2_read (f : PointField→+*S) (g : S) :
    archiveRawNormalizedR g (559:S) (2:S) 2=IntegerPolyRootReplay.eval r2Residue g := by
  rw [raw_R_expr_read f]
  simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g checked_r2

end Ring
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
