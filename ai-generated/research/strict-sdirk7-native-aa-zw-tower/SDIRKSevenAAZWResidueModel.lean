module
public import SDIRKSevenAASpectral101FirstStage
public import SDIRKSevenFractionalRootStage

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.FiniteFreeResidueLift
open Polynomial
open scoped Matrix

noncomputable section

/-- The unchanged literal columns of F, in the actual S variable. -/
def aaFColumn {R : Type*} [CommRing R] (s : R) (i : Fin 31) : R :=
  (primaryInZ i).eval₂ (Int.castRingHom R) s

theorem aaFColumn_map {R T : Type*} [CommRing R] [CommRing T]
    (f : R→+*T) (s : R) (i : Fin 31) : f (aaFColumn s i)=aaFColumn (f s) i := by
  unfold aaFColumn
  rw [hom_eval₂]
  congr 1
  ext n
  exact map_intCast f n

theorem aaFColumn_eval {R : Type*} [CommRing R] (s z : R) :
    (finitePolynomial (aaFColumn s)).eval z=aaProjectionF s z := by
  rw [←eval₂_id,finitePolynomial_eval₂]
  exact primaryInZ_read s z

/-- The unchanged physical cubic Q, with W as its last variable.
The other two arguments remain the actual inverse diagonal and sum. -/
def aaQColumn {R : Type*} [CommRing R] (z s : R) (i : Fin 4) : R :=
  coeffBiv z s (qCoeffs i)

theorem aaQColumn_map {R T : Type*} [CommRing R] [CommRing T]
    (f : R→+*T) (z s : R) (i : Fin 4) : f (aaQColumn z s i)=aaQColumn (f z) (f s) i := by
  unfold aaQColumn
  simp only [coeffBivMap_apply]
  change f (TowerVector.ure (TowerVector.ure (fun c:Int=>(c:R)) z) s (qCoeffs i))=
    TowerVector.ure (TowerVector.ure (fun c:Int=>(c:T)) (f z)) (f s) (qCoeffs i)
  simp_rw [ure_map_hom,map_intCast]

theorem aaQColumn_zero {K : Type*} [Field K] [CharZero K]
    {z u v : K} (p : AAAlgebraicPoint z u v) :
    (finitePolynomial (aaQColumn z (u+v))).eval (u*v)=0 := by
  rw [←eval₂_id,finitePolynomial_eval₂]
  change evalCoeffs (fun i=>coeffBiv z (u+v) (qCoeffs i)) (u*v)=0
  simp_rw [primaryQ_read]
  rw [aa_symQ_exact,p.Q]

/-- The finite models below are completely independent of the putative
real method and of all exact fractional denominator choices. -/
abbrev AAResS := Spectral101Residue
abbrev aaResSRoot : AAResS := finiteSpectralSum
abbrev aaResFCoeffs : Fin 31→AAResS := aaFColumn aaResSRoot
abbrev aaResZPoly (iF : AAResS) : AAResS[X] := finiteMonic aaResFCoeffs iF
abbrev AAResZ (iF : AAResS) := MonicQuotient.Q (aaResZPoly iF)

abbrev aaResZS (iF : AAResS) : AAResZ iF := algebraMap AAResS (AAResZ iF) aaResSRoot
abbrev aaResZRoot (iF : AAResS) : AAResZ iF := MonicQuotient.root (aaResZPoly iF)
abbrev aaResQCoeffs (iF : AAResS) : Fin 4→AAResZ iF := aaQColumn (aaResZRoot iF) (aaResZS iF)
abbrev aaResWPoly {iF : AAResS} (iQ : AAResZ iF) : (AAResZ iF)[X] :=
  finiteMonic (aaResQCoeffs iF) iQ
abbrev AAResW {iF : AAResS} (iQ : AAResZ iF) := MonicQuotient.Q (aaResWPoly iQ)

abbrev aaResWS {iF : AAResS} (iQ : AAResZ iF) : AAResW iQ :=
  algebraMap (AAResZ iF) (AAResW iQ) (aaResZS iF)
abbrev aaResWZ {iF : AAResS} (iQ : AAResZ iF) : AAResW iQ :=
  algebraMap (AAResZ iF) (AAResW iQ) (aaResZRoot iF)
abbrev aaResWRoot {iF : AAResS} (iQ : AAResZ iF) : AAResW iQ := MonicQuotient.root (aaResWPoly iQ)

/-- Complete residual finite arithmetic interface: two literal leading
inverses and the physical two-generator unit ideal in the fixed tower. -/
structure AAResidueZWReceipts where
  fInv : AAResS
  fLeader : fInv * aaResFCoeffs (Fin.last 30)=1
  qInv : AAResZ fInv
  qLeader : qInv * aaResQCoeffs fInv (Fin.last 3)=1
  unitIdeal : Ideal.span (Set.range (aaCubicNormGenerators
      (aaResWZ qInv) (aaResWS qInv) (aaResWRoot qInv)))=⊤

#print axioms aaFColumn_eval
#print axioms aaQColumn_zero
#print axioms aaQColumn_map

end
end RKResearch.Certified.MixedResidue.AAFour
end
