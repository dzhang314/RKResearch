module

public import RKCert.ReviewedNative.ERK10Q3TowerData
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step00
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step01
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step02
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step03
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step04
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step05
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step06
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step07
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step08
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Step09
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Primitive
public import RKCert.ReviewedNative.ERK10Q3TowerCheck7Product2

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A7 : ∀ i, checkA packet 7 i = true := by
  intro i
  have hlt : i.val < 10 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_A7_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_A7_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_A7_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_A7_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_A7_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_A7_5
  · have hi : i=⟨6,by decide⟩ := Fin.ext h6
    rw [hi]
    exact chk_A7_6
  · have hi : i=⟨7,by decide⟩ := Fin.ext h7
    rw [hi]
    exact chk_A7_7
  · have hi : i=⟨8,by decide⟩ := Fin.ext h8
    rw [hi]
    exact chk_A7_8
  · have hi : i=⟨9,by decide⟩ := Fin.ext h9
    rw [hi]
    exact chk_A7_9
theorem chk_C7 : ∀ i, checkC packet 7 i = true := by
  intro i
  have hlt : i.val < 10 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_C7_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_C7_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_C7_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_C7_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_C7_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_C7_5
  · have hi : i=⟨6,by decide⟩ := Fin.ext h6
    rw [hi]
    exact chk_C7_6
  · have hi : i=⟨7,by decide⟩ := Fin.ext h7
    rw [hi]
    exact chk_C7_7
  · have hi : i=⟨8,by decide⟩ := Fin.ext h8
    rw [hi]
    exact chk_C7_8
  · have hi : i=⟨9,by decide⟩ := Fin.ext h9
    rw [hi]
    exact chk_C7_9
theorem chk_product7_0 : ∀ i j, checkProduct packet 7 0 i j = true := by decide +kernel
theorem chk_product7_1 : ∀ i j, checkProduct packet 7 1 i j = true := by decide +kernel
theorem chk_silent7 : ∀ i, checkSilent packet 7 i = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
