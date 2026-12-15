module

import RKCert.ReviewedNative.Chronological.ComplementaryPath

open RKResearch.Certified.Graded Chronological

private def endpointPath : List DirkChargeMove :=
  [.front,.front,.front,.pair] ++
    (List.replicate 10 [.front,.front,.pair]).flatten ++ [.front] ++ List.replicate 28 .pair ++
    [0,2,2,4,0,2,2,3,1,2,2,2].flatMap (fun n => List.replicate n .rear ++ [.pair]) ++ [.rear,.rear]

set_option maxRecDepth 4096 in
private theorem endpointReceipt :
    endpointComplementaryPathCredit 256 78 endpointPath 2 127 = some 3699 := by
  decide +kernel

private theorem order256_z78_endpoint_block {K : Type*} [Field K] {s : ℕ} [NeZero s]
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78) (first : A 0 0 = 0)
    (block : ∀ i : Fin s, A i i = 0 → nodes A i = 0 → ∀ j, j ≤ i → nodes A j = 0) :
    3828 ≤ s := by
  apply ho.dirk_stages_of_endpoint_complementary_path ha (by decide) hz _ block endpointReceipt
  intro i
  rcases lt_or_eq_of_le (Fin.zero_le i) with hi | hi
  · exact ha hi
  · rwa [← hi]

#check @HasACWordOrder.dirk_stages_of_endpoint_complementary_path
#print axioms endpointReceipt
#print axioms HasACWordOrder.dirk_stages_of_endpoint_complementary_path
#print axioms order256_z78_endpoint_block
