module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockFaceLiteral

@[expose] public section

/-! Actual first quadratic clock chart, and its explicit finite
read objective. The literal face fixture is only candidate data
until the coefficient congruence is checked against the stock tensor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The diagonal is the inner polynomial variable; the other
variable is the first face ordinate. -/
noncomputable def quadraticClockChart (a b : K) : (K[X])[X] :=
  (archiveOppositeS (X:K[X]) (C (1+a))).comp
    (C (C ((3+b)/2))+C (X:K[X])*X)

/-- Only a width-four exact diagonal gate is needed to expose
the exact t³ factor and identify its constant face. No arithmetic
about the moment words or the numerator I3 is used in this read. -/
theorem quadratic_clock_face_of_exact_width_four (a b : K)
    (checked : C ((X:K[X])^4)∣
      quadraticClockChart a b-C ((X:K[X])^3)*(quadraticClockFaceLiteral (a+b)).map C) :
    ∃F : (K[X])[X], quadraticClockChart a b=C ((X:K[X])^3)*F ∧
      F.map (evalRingHom (0:K))=quadraticClockFaceLiteral (a+b) := by
  let L:=quadraticClockFaceLiteral (a+b)
  let P:=quadraticClockChart a b
  change C ((X:K[X])^4)∣P-C ((X:K[X])^3)*L.map C at checked
  obtain ⟨Q,eq⟩:=checked
  have e : P=C ((X:K[X])^3)*L.map C+C ((X:K[X])^4)*Q := sub_eq_iff_eq_add'.mp eq
  have mulX : (C ((X:K[X])^3) : (K[X])[X])*C (X:K[X])=C ((X:K[X])^4) := by
    rw [←map_mul,←pow_succ]
  refine ⟨L.map C+C (X:K[X])*Q,?_,?_⟩
  · change P=C ((X:K[X])^3)*(L.map C+C (X:K[X])*Q)
    rw [mul_add,←mul_assoc,mulX]
    exact e
  · change (L.map C+C (X:K[X])*Q).map (evalRingHom (0:K))=L
    have e0 : (evalRingHom (0:K)).comp (C:K→+*K[X])=RingHom.id K := by
      ext x
      simp only [RingHom.comp_apply,coe_evalRingHom,eval_C,RingHom.id_apply]
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,coe_evalRingHom,eval_X,C_0,zero_mul,
      add_zero,Polynomial.map_map,e0,Polynomial.map_id]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
