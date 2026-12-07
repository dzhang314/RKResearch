module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentWord
public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The small two-head reciprocal word read is tied to the actual
four-term paid trace, independently of any regular cell tables. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open IntegralWord SmallProjectiveCubicCut ShiftedWords DepthEight.Accelerated

variable {K : Type*} [Field K] [CharZero K]

theorem balanced_moment_trace_pays (g u v : K) (w : List (Option K))
    (budget : w.length≤3) :
    g^6*balancedMomentFlow g u v (w.map affine)=
      (161280:K)*trace g (g*u) (g*v) (w.map (markCode g)) := by
  let p : List (Option K):=[none,some (g*(1+u))]
  let q : List (Option K):=[none,none]
  have pLen : (p++w).length≤5:=by
    simp only [p,List.length_append,List.length_cons,List.length_nil]
    omega
  have qLen : (q++w).length≤5:=by
    simp only [q,List.length_append,List.length_cons,List.length_nil]
    omega
  have pCode : p.map (markCode g)=frontMark g (g*u) := by
    change [Letter.hop g,Letter.mark (g*(1+u))]=[Letter.hop g,Letter.mark (g+g*u)]
    rw [mul_add,mul_one]
  have qCode : q.map (markCode g)=twiceHop g:=rfl
  let A:=signedRawProfile g (g*v) (frontMark g (g*u)++w.map (markCode g))
  let B:=signedRawProfile g (g*v) (twiceHop g++w.map (markCode g))
  let P:=signedArchiveFlow g v (p.map affine++w.map affine) 0
  let Q:=signedArchiveFlow g v (q.map affine++w.map affine) 0
  let k:=4*u-(1+2*u-u^2)*(2-u)
  have paidP : g^3*P=(80640:K)*A := by
    simpa only [P,A,List.map_append,pCode] using signed_archive_flow_pays g v (p++w) pLen
  have paidQ : g^3*Q=(80640:K)*B := by
    simpa only [Q,B,List.map_append,qCode] using signed_archive_flow_pays g v (q++w) qLen
  have once : g^3*balancedMomentFlow g u v (w.map affine)=
      (161280:K)*((3*u-2)*A-k*B) := by
    change g^3*((2*(3*u-2))*P-(2*k)*Q)=_
    linear_combination (2*(3*u-2))*paidP-(2*k)*paidQ
  have t : trace g (g*u) (g*v) (w.map (markCode g))=
      slope g (g*u)*A-CubicReads.feedCoefficient g (g*u)*B := by
    simp only [A,B,trace,signedRawProfile,List.append_assoc]
    ring
  calc
    _=g^3*(g^3*balancedMomentFlow g u v (w.map affine)):=by ring
    _=_:=by
      rw [once,t]
      unfold k slope CubicReads.feedCoefficient
      ring

/-- Exact reciprocal scaling to the paid trace. No cancellation of
g, x, a cofactor or a nodal difference is hidden in this endpoint. -/
theorem reciprocal_moment_trace (g x u v : K) (hx : x*g=1)
    (w : List (Option K)) (budget : w.length≤3) :
    g^6*leftEval (signedHead x u)
      (reciprocalApply x (w.map affine) (signedHead x v).eval)=
      (161280:K)*x^(hopCount (w.map affine)+4)*
        trace g (g*u) (g*v) (w.map (markCode g)) := by
  rw [←balanced_reciprocal g x u v hx (w.map affine)
    (by simpa only [List.length_map] using budget)]
  linear_combination x^(hopCount (w.map affine)+4)*balanced_moment_trace_pays g u v w budget

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
