module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_product4_3_0 : ∀ j, checkProduct packet 4 3 ⟨0,by decide⟩ j = true := by decide +kernel
theorem chk_product4_3_1 : ∀ j, checkProduct packet 4 3 ⟨1,by decide⟩ j = true := by decide +kernel
theorem chk_product4_3_2 : ∀ j, checkProduct packet 4 3 ⟨2,by decide⟩ j = true := by decide +kernel
theorem chk_product4_3_3 : ∀ j, checkProduct packet 4 3 ⟨3,by decide⟩ j = true := by decide +kernel
theorem chk_product4_3 : ∀ i j, checkProduct packet 4 3 i j = true := by
  intro i j
  have hlt : i.val < 4 := i.isLt
  have hl : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hl with h0|h1|h2|h3
  · have hi : i=⟨0,by decide⟩ := Fin.ext h0
    rw [hi]
    exact chk_product4_3_0 j
  · have hi : i=⟨1,by decide⟩ := Fin.ext h1
    rw [hi]
    exact chk_product4_3_1 j
  · have hi : i=⟨2,by decide⟩ := Fin.ext h2
    rw [hi]
    exact chk_product4_3_2 j
  · have hi : i=⟨3,by decide⟩ := Fin.ext h3
    rw [hi]
    exact chk_product4_3_3 j

end RKResearch.Certified.ERK10Q3TowerData
