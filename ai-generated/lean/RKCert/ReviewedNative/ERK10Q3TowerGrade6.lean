module

public import RKCert.ReviewedNative.ERK10Q3TowerData
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step00
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step01
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step02
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step03
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step04
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step05
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step06
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Step07
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Primitive
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Product2
public import RKCert.ReviewedNative.ERK10Q3TowerCheck6Product3

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A6 : ∀ i, checkA packet 6 i = true := by
  intro i
  have hlt : i.val < 8 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5|h6|h7
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_A6_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_A6_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_A6_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_A6_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_A6_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_A6_5
  · have hi : i=⟨6,by decide⟩ := Fin.ext h6
    rw [hi]
    exact chk_A6_6
  · have hi : i=⟨7,by decide⟩ := Fin.ext h7
    rw [hi]
    exact chk_A6_7
theorem chk_C6 : ∀ i, checkC packet 6 i = true := by
  intro i
  have hlt : i.val < 8 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5|h6|h7
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_C6_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_C6_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_C6_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_C6_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_C6_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_C6_5
  · have hi : i=⟨6,by decide⟩ := Fin.ext h6
    rw [hi]
    exact chk_C6_6
  · have hi : i=⟨7,by decide⟩ := Fin.ext h7
    rw [hi]
    exact chk_C6_7
theorem chk_product6_0 : ∀ i j, checkProduct packet 6 0 i j = true := by decide +kernel
theorem chk_product6_1 : ∀ i j, checkProduct packet 6 1 i j = true := by decide +kernel
theorem chk_silent6 : ∀ i, checkSilent packet 6 i = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
