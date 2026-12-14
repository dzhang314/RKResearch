module
public import RKCert.EndpointPhysical
public import RKCert.DirkShortTrace
import RKCert.ReviewedNative.NativeQuinticPorts
@[expose] public section
namespace RKCert.Endpoint
open Polynomial
variable {K:Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4500000

/-- The 4+3 two-pivot moment rule excludes every quintic over any characteristic-zero field. -/
theorem normalized_four_three (c:Fin 6→K) (a:K) (ha:a≠0) (neq:a≠1)
    (one:∀k:Fin 4,moment c 1 (k.val+1)=0) (two:∀k:Fin 3,moment c a (k.val+2)-moment c a (k.val+1)=0) : c=0 :=by
  exact RKCert.ReviewedNative.Quintic.normalized_four_three c a ha neq one two
end RKCert.Endpoint
namespace RKCert.EndpointPhysical
open RKCert.Endpoint Polynomial
variable {K:Type*} [Field K] [CharZero K]
/-- Genuine physical (unnormalized) clocks. -/
theorem physical_four_three (c:Fin 6→K) {u v:K} (hu:u≠0) (hv:v≠0) (different:v≠u)
    (one:∀k:Fin 4,moment c u (k.val+1)=0)
    (two:∀k:Fin 3,moment c v (k.val+2)-u*moment c v (k.val+1)=0) : c=0:=by
  exact RKCert.ReviewedNative.Quintic.physical_four_three c hu hv different one two

/-- The reusable formal-primitive 4+3 obstruction on every original
degree-at-most-five polynomial. No monicity or real embedding. -/
theorem quintic_four_three (P:K[X]) (dp:P.natDegree≤5) {u v:K}
    (hu:u≠0) (hv:v≠0) (different:v≠u)
    (first:∀k:Fin 4,(Paired.primitive (X^(k.val+1)*P)).eval u=0)
    (next:∀k:Fin 3,(Paired.primitive (X^(k.val+1)*((X-C u)*P))).eval v=0) : P=0:=by
  have bridge (Q : K[X]) : Paired.primitive Q = RKResearch.Certified.Graded.primitive Q := by
    ext j
    cases j with
    | zero => rw [Paired.primitive_coeff_zero,RKResearch.Certified.Graded.primitive_coeff_zero]
    | succ j => rw [Paired.primitive_coeff_succ,RKResearch.Certified.Graded.primitive_coeff_succ]
  refine RKCert.ReviewedNative.Quintic.quintic_four_three P dp hu hv different ?_ ?_
  · intro k
    rw [←bridge]
    exact first k
  · intro k
    rw [←bridge]
    exact next k
end RKCert.EndpointPhysical

