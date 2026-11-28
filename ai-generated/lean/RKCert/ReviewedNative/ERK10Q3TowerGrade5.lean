module

public import RKCert.ReviewedNative.ERK10Q3TowerData
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Step00
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Step01
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Step02
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Step03
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Step04
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Step05
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Primitive
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Product2
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Product3
public import RKCert.ReviewedNative.ERK10Q3TowerCheck5Product4

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A5 : ∀ i, checkA packet 5 i = true := by
  intro i
  have hlt : i.val < 6 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_A5_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_A5_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_A5_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_A5_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_A5_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_A5_5
theorem chk_C5 : ∀ i, checkC packet 5 i = true := by
  intro i
  have hlt : i.val < 6 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_C5_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_C5_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_C5_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_C5_3
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_C5_4
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_C5_5
theorem chk_product5_0 : ∀ i j, checkProduct packet 5 0 i j = true := by decide +kernel
theorem chk_product5_1 : ∀ i j, checkProduct packet 5 1 i j = true := by decide +kernel
theorem chk_silent5 : ∀ i, checkSilent packet 5 i = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
