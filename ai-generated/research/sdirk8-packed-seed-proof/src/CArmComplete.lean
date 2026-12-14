module

public import AuditSDIRK8PrimitiveCReadout
public import CArmGateCross
public import CArmGateA
public import CArmGateM
public import CArmGateLo
public import CArmGateMix
public import CArmGateHi
public import CArmGateSum

public section
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveC
open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain
open scoped BigOperators

/-- Exact grouped nodal square; no real-root or reciprocal assertion. -/
theorem eval_grouped_C_checked {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    groupedRow.out.read y =
      (∏ i : Fin 5, (2*eval (IntegerGuard.atClock i.val) y - eval IntegerGuard.zd y)) *
        ((4 : K)^20 * eval (IntegerGuard.zProd ((List.range 5).map IntegerGuard.diffNum)) y) :=
  eval_grouped_of_gates root cross_checked a_checked m_checked lo_checked mix_checked hi_checked sum_checked

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveC
