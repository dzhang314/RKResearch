module

public import RKCert.NearOrder.ThirteenFixedData
-- Kernel reduction needs the implementation bodies of the eager array
-- traversal and vector operations; the public theorem uses neither API.
import all Init.Data.Array.Basic
import all Init.Data.Vector.Basic
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKCert.NearOrder.ThirteenBallModel
open RKResearch.Certified.RationalBallSecant
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem center0 : checkCorrection (compactSystem 0 data0) data0.Q data0.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope0 : checkSlope (compactSystem 0 data0) data0.Q data0.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center1 : checkCorrection (compactSystem 1 data1) data1.Q data1.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope1 : checkSlope (compactSystem 1 data1) data1.Q data1.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center2 : checkCorrection (compactSystem 2 data2) data2.Q data2.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope2 : checkSlope (compactSystem 2 data2) data2.Q data2.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center3 : checkCorrection (compactSystem 3 data3) data3.Q data3.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope3 : checkSlope (compactSystem 3 data3) data3.Q data3.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center4 : checkCorrection (compactSystem 4 data4) data4.Q data4.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope4 : checkSlope (compactSystem 4 data4) data4.Q data4.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center5 : checkCorrection (compactSystem 5 data5) data5.Q data5.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope5 : checkSlope (compactSystem 5 data5) data5.Q data5.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center6 : checkCorrection (compactSystem 6 data6) data6.Q data6.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope6 : checkSlope (compactSystem 6 data6) data6.Q data6.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center7 : checkCorrection (compactSystem 7 data7) data7.Q data7.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope7 : checkSlope (compactSystem 7 data7) data7.Q data7.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center8 : checkCorrection (compactSystem 8 data8) data8.Q data8.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope8 : checkSlope (compactSystem 8 data8) data8.Q data8.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center9 : checkCorrection (compactSystem 9 data9) data9.Q data9.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope9 : checkSlope (compactSystem 9 data9) data9.Q data9.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center10 : checkCorrection (compactSystem 10 data10) data10.Q data10.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope10 : checkSlope (compactSystem 10 data10) data10.Q data10.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center11 : checkCorrection (compactSystem 11 data11) data11.Q data11.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope11 : checkSlope (compactSystem 11 data11) data11.Q data11.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

private theorem center12 : checkCorrection (compactSystem 12 data12) data12.Q data12.center ((1:ℚ)/10^18)=true := by
  decide +kernel
private theorem slope12 : checkSlope (compactSystem 12 data12) data12.Q data12.center ((1:ℚ)/10^12) ((1:ℚ)/2)=true := by
  decide +kernel

/-- For every one of the thirteen conditions, a normalized real five-stage
explicit tableau satisfies the other twelve. Together with the stage bound,
this proves inclusion-minimality of the specified condition set. -/
theorem thirteen_inclusion_minimal (k : Fin 13) :
    ∃ A : Fin 5→Fin 5→ℝ, ∃ b : Fin 5→ℝ,
      StrictLower A ∧ (∑ i,b i)=1 ∧
      ∀ i : Fin 13,i≠k→((treeAt i).density:ℝ)*weight A b (treeAt i)=1 := by
  fin_cases k
  · exact certificate_realization 0 data0 center0 slope0
  · exact certificate_realization 1 data1 center1 slope1
  · exact certificate_realization 2 data2 center2 slope2
  · exact certificate_realization 3 data3 center3 slope3
  · exact certificate_realization 4 data4 center4 slope4
  · exact certificate_realization 5 data5 center5 slope5
  · exact certificate_realization 6 data6 center6 slope6
  · exact certificate_realization 7 data7 center7 slope7
  · exact certificate_realization 8 data8 center8 slope8
  · exact certificate_realization 9 data9 center9 slope9
  · exact certificate_realization 10 data10 center10 slope10
  · exact certificate_realization 11 data11 center11 slope11
  · exact certificate_realization 12 data12 center12 slope12


#print axioms thirteen_inclusion_minimal
end RKCert.NearOrder.ThirteenBallModel
