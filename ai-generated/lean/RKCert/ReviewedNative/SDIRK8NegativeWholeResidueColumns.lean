module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeResidueColumn0
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open IntegerPolyRootReplay BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 4096 in
theorem whole_col1 : wholeColumnL 1=wholeColumnR 1 := by decide

set_option maxRecDepth 4096 in
theorem whole_col2 : wholeColumnL 2=wholeColumnR 2 := by decide

set_option maxRecDepth 4096 in
theorem whole_col3 : wholeColumnL 3=wholeColumnR 3 := by decide

set_option maxRecDepth 4096 in
theorem whole_col4 : wholeColumnL 4=wholeColumnR 4 := by decide

set_option maxRecDepth 4096 in
theorem whole_col5 : wholeColumnL 5=wholeColumnR 5 := by decide

set_option maxRecDepth 4096 in
theorem whole_col6 : wholeColumnL 6=wholeColumnR 6 := by decide

theorem whole_columns (i : Fin 7) : wholeColumnL i=wholeColumnR i := by
  fin_cases i
  · exact whole_col0
  · exact whole_col1
  · exact whole_col2
  · exact whole_col3
  · exact whole_col4
  · exact whole_col5
  · exact whole_col6

theorem whole_carrier_check :
    wholeNegativeFibre.carrierCheck 1213 carrierData=true := by
  apply beq_iff_eq.mpr
  change clean 1213 wholeDiagonalData 70 wholeCarrierMonic=
    clean 1213 wholeDiagonalData 70 (BivariateResidue.scale wholeLeadInverse carrierData)
  have leftSize : wholeCarrierMonic.length=7 := by decide
  have rightSize : carrierData.length=7 := by decide
  unfold clean BivariateResidue.scale
  apply List.ext_getElem
  · rw [List.length_map,List.length_map,List.length_map,leftSize,rightSize]
  · intro i hi _
    have h7 : i<7 := by simpa only [List.length_map,leftSize] using hi
    have hl : i<wholeCarrierMonic.length := by simpa only [leftSize] using h7
    have hr : i<carrierData.length := by simpa only [rightSize] using h7
    have check := whole_columns ⟨i,h7⟩
    simp only [List.getElem_map]
    simpa only [wholeColumnL,wholeColumnR,List.getD_eq_getElem?_getD,
      getElem?_pos wholeCarrierMonic i hl,getElem?_pos carrierData i hr,Option.getD_some] using check

theorem whole_monic_opening_root {K : Type*} [CommRing K] (z t : K)
    (ch : ((1213:ℤ):K)=0) (root : IntegerPolyRootReplay.eval wholeDiagonalData z=0)
    (c : carrier z t=0) : evaluate z t wholeCarrierMonic=0 := by
  have eq : clean 1213 wholeDiagonalData 70 wholeCarrierMonic=
      clean 1213 wholeDiagonalData 70 (BivariateResidue.scale wholeLeadInverse carrierData) :=
    beq_iff_eq.mp whole_carrier_check
  have out := congrArg (evaluate z t) eq
  rw [evaluate_clean 1213 ch root,evaluate_clean 1213 ch root,evaluate_scale,
    eval_tensor_eq z t carrierData,show tensorRead z t carrierData=0 from c,mul_zero] at out
  exact out

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
