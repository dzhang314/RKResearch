module

import RKCert.ReviewedNative.EndpointQuadratureCount

open scoped Classical

namespace RKResearch.Certified.EndpointQuadratureCountAudit

open RKResearch RKResearch.Certified.Graded
open RKResearch.Certified.Graded.SignedQuadrature
open RKResearch.Certified.Graded.EffectiveDonors

-- At order twelve the individual terminal weight counts even when
-- the entire unit-abscissa aggregate cancels.
example {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]
    {A : Matrix ι ι K} {w : ι → K} (h : HasOrder 12 A w)
    (i : ι) (hi : nodes A i = 1) (hw : w i ≠ 0) (hcancel : clockMass (nodes A) w 1 = 0) :
    7 ≤ ((Finset.univ.filter fun j => w j ≠ 0).image (nodes A)).card ∧
      (1 : K) ∉ activeAggregates (nodes A) w := by
  refine ⟨?_, fun hmem => activeAggregates_mass_ne_zero hmem hcancel⟩
  simpa using order_half_add_one_le_individually_weighted_sites h i hi hw

#print axioms RKCert.ReviewedNative.FormalSignedQuadrature.UnitLaw.nonunit_support_budget
#print axioms order_half_le_nonunit_aggregates
#print axioms order_half_add_one_le_individually_weighted_sites

end RKResearch.Certified.EndpointQuadratureCountAudit
