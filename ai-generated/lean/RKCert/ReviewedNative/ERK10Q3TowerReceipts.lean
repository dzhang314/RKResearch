module

public import RKCert.ReviewedNative.ERK10Q3TowerBasic
public import RKCert.ReviewedNative.ERK10Q3TowerGrade0
public import RKCert.ReviewedNative.ERK10Q3TowerGrade1
public import RKCert.ReviewedNative.ERK10Q3TowerGrade2
public import RKCert.ReviewedNative.ERK10Q3TowerGrade3
public import RKCert.ReviewedNative.ERK10Q3TowerGrade4
public import RKCert.ReviewedNative.ERK10Q3TowerGrade5
public import RKCert.ReviewedNative.ERK10Q3TowerGrade6
public import RKCert.ReviewedNative.ERK10Q3TowerGrade7
public import RKCert.ReviewedNative.ERK10Q3TowerGrade8
public import RKCert.ReviewedNative.ERK10Q3TowerGrade9

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 100000
theorem receipts : Receipts packet := by
  refine ⟨chk_node,?_,?_,?_,?_,?_,?_,chk_bush⟩
  · intro d hd i
    have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chk_A0 i
    · exact chk_A1 i
    · exact chk_A2 i
    · exact chk_A3 i
    · exact chk_A4 i
    · exact chk_A5 i
    · exact chk_A6 i
    · exact chk_A7 i
    · exact chk_A8 i
  · intro d hd i
    have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chk_C0 i
    · exact chk_C1 i
    · exact chk_C2 i
    · exact chk_C3 i
    · exact chk_C4 i
    · exact chk_C5 i
    · exact chk_C6 i
    · exact chk_C7 i
    · exact chk_C8 i
  · intro d e hd i j
    have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact chk_product0_0 i j
      · exact chk_product0_1 i j
      · exact chk_product0_2 i j
      · exact chk_product0_3 i j
      · exact chk_product0_4 i j
      · exact chk_product0_5 i j
      · exact chk_product0_6 i j
      · exact chk_product0_7 i j
      · exact chk_product0_8 i j
      · exact chk_product0_9 i j
    · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact chk_product1_0 i j
      · exact chk_product1_1 i j
      · exact chk_product1_2 i j
      · exact chk_product1_3 i j
      · exact chk_product1_4 i j
      · exact chk_product1_5 i j
      · exact chk_product1_6 i j
      · exact chk_product1_7 i j
      · exact chk_product1_8 i j
    · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact chk_product2_0 i j
      · exact chk_product2_1 i j
      · exact chk_product2_2 i j
      · exact chk_product2_3 i j
      · exact chk_product2_4 i j
      · exact chk_product2_5 i j
      · exact chk_product2_6 i j
      · exact chk_product2_7 i j
    · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact chk_product3_0 i j
      · exact chk_product3_1 i j
      · exact chk_product3_2 i j
      · exact chk_product3_3 i j
      · exact chk_product3_4 i j
      · exact chk_product3_5 i j
      · exact chk_product3_6 i j
    · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
      · exact chk_product4_0 i j
      · exact chk_product4_1 i j
      · exact chk_product4_2 i j
      · exact chk_product4_3 i j
      · exact chk_product4_4 i j
      · exact chk_product4_5 i j
    · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl
      · exact chk_product5_0 i j
      · exact chk_product5_1 i j
      · exact chk_product5_2 i j
      · exact chk_product5_3 i j
      · exact chk_product5_4 i j
    · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
      rcases hh with rfl|rfl|rfl|rfl
      · exact chk_product6_0 i j
      · exact chk_product6_1 i j
      · exact chk_product6_2 i j
      · exact chk_product6_3 i j
    · have hh : e=0 ∨ e=1 ∨ e=2 := by omega
      rcases hh with rfl|rfl|rfl
      · exact chk_product7_0 i j
      · exact chk_product7_1 i j
      · exact chk_product7_2 i j
    · have hh : e=0 ∨ e=1 := by omega
      rcases hh with rfl|rfl
      · exact chk_product8_0 i j
      · exact chk_product8_1 i j
    · have hh : e=0 := by omega
      rcases hh with rfl
      · exact chk_product9_0 i j
  · intro d hd
    have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chk_primitive0
    · exact chk_primitive1
    · exact chk_primitive2
    · exact chk_primitive3
    · exact chk_primitive4
    · exact chk_primitive5
    · exact chk_primitive6
    · exact chk_primitive7
    · exact chk_primitive8
  · intro d hd i
    have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chk_silent0 i
    · exact chk_silent1 i
    · exact chk_silent2 i
    · exact chk_silent3 i
    · exact chk_silent4 i
    · exact chk_silent5 i
    · exact chk_silent6 i
    · exact chk_silent7 i
    · exact chk_silent8 i
    · exact chk_silent9 i
  · intro d hd
    have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chk_scalar0
    · exact chk_scalar1
    · exact chk_scalar2
    · exact chk_scalar3
    · exact chk_scalar4
    · exact chk_scalar5
    · exact chk_scalar6
    · exact chk_scalar7
    · exact chk_scalar8
    · exact chk_scalar9


end RKResearch.Certified.ERK10Q3TowerData
