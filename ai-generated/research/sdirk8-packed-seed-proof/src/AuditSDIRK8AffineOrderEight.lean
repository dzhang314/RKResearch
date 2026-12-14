module

public import AuditSDIRK8EndBridge
public import AuditSDIRK8CenterMatch

public section

/-! Exact affine word order eight for the selected strict tableau.
No assumed packet comparison or scalar residual survives at this endpoint. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open Graded (HasACWordOrder)
open scoped Matrix

theorem eval_selected_hasACWordOrder_eight_native
    {K : Type*} [Field K] [CharZero K] {y : K} (root : eval P y = 0) :
    HasACWordOrder 8 ((qEval z y)⁻¹ • B y) (b y) :=
  eval_selected_hasACWordOrder_eight_of_center root
    (eval_selected_center_match root (eval_selected_packet_moments root))

#print axioms eval_selected_hasACWordOrder_eight_native

end RKResearch.Certified.SDIRK8ACWordWitness
