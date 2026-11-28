module

public import RKCert.ReviewedNative.ERK10Q3TowerData
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step00
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step01
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step02
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step03
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step04
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step05
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step06
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step07
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step08
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step09
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step10
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Step11
public import RKCert.ReviewedNative.ERK10Q3TowerCheck8Primitive

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A8 : ∀ i, checkA packet 8 i = true := by
  intro i
  have hlt : i.val < 12 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_A8_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_A8_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_A8_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_A8_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_A8_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_A8_5
  · have hi : i=⟨6,by decide⟩ := Fin.ext h6
    rw [hi]
    exact chk_A8_6
  · have hi : i=⟨7,by decide⟩ := Fin.ext h7
    rw [hi]
    exact chk_A8_7
  · have hi : i=⟨8,by decide⟩ := Fin.ext h8
    rw [hi]
    exact chk_A8_8
  · have hi : i=⟨9,by decide⟩ := Fin.ext h9
    rw [hi]
    exact chk_A8_9
  · have hi : i=⟨10,by decide⟩ := Fin.ext h10
    rw [hi]
    exact chk_A8_10
  · have hi : i=⟨11,by decide⟩ := Fin.ext h11
    rw [hi]
    exact chk_A8_11
theorem chk_C8 : ∀ i, checkC packet 8 i = true := by
  intro i
  have hlt : i.val < 12 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_C8_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_C8_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_C8_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_C8_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_C8_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_C8_5
  · have hi : i=⟨6,by decide⟩ := Fin.ext h6
    rw [hi]
    exact chk_C8_6
  · have hi : i=⟨7,by decide⟩ := Fin.ext h7
    rw [hi]
    exact chk_C8_7
  · have hi : i=⟨8,by decide⟩ := Fin.ext h8
    rw [hi]
    exact chk_C8_8
  · have hi : i=⟨9,by decide⟩ := Fin.ext h9
    rw [hi]
    exact chk_C8_9
  · have hi : i=⟨10,by decide⟩ := Fin.ext h10
    rw [hi]
    exact chk_C8_10
  · have hi : i=⟨11,by decide⟩ := Fin.ext h11
    rw [hi]
    exact chk_C8_11
theorem chk_product8_0 : ∀ i j, checkProduct packet 8 0 i j = true := by decide +kernel
theorem chk_product8_1 : ∀ i j, checkProduct packet 8 1 i j = true := by decide +kernel
theorem chk_silent8 : ∀ i, checkSilent packet 8 i = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
