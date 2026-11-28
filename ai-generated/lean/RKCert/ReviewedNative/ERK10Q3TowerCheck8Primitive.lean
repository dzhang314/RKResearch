module

public import RKCert.ReviewedNative.ERK10Q3TowerData
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt00
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt01
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt02
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt03
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt04
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt05
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt06
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt07
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt08
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt09
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt10
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt11
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt12
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt13
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8PrimitiveAt14

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_primitive8 : checkPrimitive packet 8 = true := by
  apply List.all_eq_true.mpr
  intro i _
  have hlt : i.val < 15 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14
  · have hi : i=(0:Fin 15) := Fin.ext h0
    rw [hi]
    exact decide_eq_true (chk_prim8_at0)
  · have hi : i=(1:Fin 15) := Fin.ext h1
    rw [hi]
    exact decide_eq_true (chk_prim8_at1)
  · have hi : i=(2:Fin 15) := Fin.ext h2
    rw [hi]
    exact decide_eq_true (chk_prim8_at2)
  · have hi : i=(3:Fin 15) := Fin.ext h3
    rw [hi]
    exact decide_eq_true (chk_prim8_at3)
  · have hi : i=(4:Fin 15) := Fin.ext h4
    rw [hi]
    exact decide_eq_true (chk_prim8_at4)
  · have hi : i=(5:Fin 15) := Fin.ext h5
    rw [hi]
    exact decide_eq_true (chk_prim8_at5)
  · have hi : i=(6:Fin 15) := Fin.ext h6
    rw [hi]
    exact decide_eq_true (chk_prim8_at6)
  · have hi : i=(7:Fin 15) := Fin.ext h7
    rw [hi]
    exact decide_eq_true (chk_prim8_at7)
  · have hi : i=(8:Fin 15) := Fin.ext h8
    rw [hi]
    exact decide_eq_true (chk_prim8_at8)
  · have hi : i=(9:Fin 15) := Fin.ext h9
    rw [hi]
    exact decide_eq_true (chk_prim8_at9)
  · have hi : i=(10:Fin 15) := Fin.ext h10
    rw [hi]
    exact decide_eq_true (chk_prim8_at10)
  · have hi : i=(11:Fin 15) := Fin.ext h11
    rw [hi]
    exact decide_eq_true (chk_prim8_at11)
  · have hi : i=(12:Fin 15) := Fin.ext h12
    rw [hi]
    exact decide_eq_true (chk_prim8_at12)
  · have hi : i=(13:Fin 15) := Fin.ext h13
    rw [hi]
    exact decide_eq_true (chk_prim8_at13)
  · have hi : i=(14:Fin 15) := Fin.ext h14
    rw [hi]
    exact decide_eq_true (chk_prim8_at14)

end RKResearch.Certified.ERK10Q3TowerData
