module

public import RKCert.ReviewedNative.ERK10Q3TowerData
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Step00
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Step01
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Step02
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Step03
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Primitive
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Product2
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Product3
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Product4
public import RKCert.ReviewedNative.ERK10Q3TowerCheck4Product5

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A4 : ∀ i, checkA packet 4 i = true := by
  intro i
  have hlt : i.val < 4 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hl with h0|h1|h2|h3
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_A4_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_A4_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_A4_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_A4_3
theorem chk_C4 : ∀ i, checkC packet 4 i = true := by
  intro i
  have hlt : i.val < 4 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hl with h0|h1|h2|h3
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_C4_0
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_C4_1
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_C4_2
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_C4_3
theorem chk_product4_0 : ∀ i j, checkProduct packet 4 0 i j = true := by decide +kernel
theorem chk_product4_1 : ∀ i j, checkProduct packet 4 1 i j = true := by decide +kernel
theorem chk_silent4 : ∀ i, checkSilent packet 4 i = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
