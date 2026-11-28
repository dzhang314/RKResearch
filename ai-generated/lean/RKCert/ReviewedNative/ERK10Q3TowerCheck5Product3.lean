module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_product5_3_0 : ∀ j, checkProduct packet 5 3 ⟨0,by decide⟩ j = true := by decide +kernel
theorem chk_product5_3_1 : ∀ j, checkProduct packet 5 3 ⟨1,by decide⟩ j = true := by decide +kernel
theorem chk_product5_3_2 : ∀ j, checkProduct packet 5 3 ⟨2,by decide⟩ j = true := by decide +kernel
theorem chk_product5_3_3 : ∀ j, checkProduct packet 5 3 ⟨3,by decide⟩ j = true := by decide +kernel
theorem chk_product5_3_4 : ∀ j, checkProduct packet 5 3 ⟨4,by decide⟩ j = true := by decide +kernel
theorem chk_product5_3_5 : ∀ j, checkProduct packet 5 3 ⟨5,by decide⟩ j = true := by decide +kernel
theorem chk_product5_3 : ∀ i j, checkProduct packet 5 3 i j = true := by
  intro i j
  have hlt : i.val < 6 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases hl with h0|h1|h2|h3|h4|h5
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_product5_3_0 j
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_product5_3_1 j
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_product5_3_2 j
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_product5_3_3 j
  · have hi : i=⟨4,by decide⟩ := Fin.ext h4
    rw [hi]
    exact chk_product5_3_4 j
  · have hi : i=⟨5,by decide⟩ := Fin.ext h5
    rw [hi]
    exact chk_product5_3_5 j

end RKResearch.Certified.ERK10Q3TowerData
