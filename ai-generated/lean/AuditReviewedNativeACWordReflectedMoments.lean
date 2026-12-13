module

import RKCert.ReviewedNative.ACWordReflectedMoments

open RKResearch FiniteRootedTree RKResearch.Certified.Graded
open scoped FiniteRootedTree

#check @reflectedStageRow_normTree_of_probes
#check @HasACWordOrder.reflectedStageRow_Φ

/-- Exact grade-five payment, without a field or a triangularity assumption. -/
private theorem word_only_reflected_row {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} {b : ι → R} (h : HasACWordOrder 5 A b) :
    row (reflectedStageRow A b 1) (Φ (leaf ◂ clockTree 1) A) = 0 := by
  have hc : ACWordTree (clockTree 1) := by
    simpa only [clockTree, bushyTree, Nat.natPred_succPNat, addBush] using
      (ACWordTree.clock ACWordTree.leaf)
  exact h.reflectedStageRow_Φ (ACWordTree.primitive hc) 1 (by decide)

#print axioms reflectedStageRow_normTree_of_probes
#print axioms HasACWordOrder.reflectedStageRow_Φ
#print axioms word_only_reflected_row
