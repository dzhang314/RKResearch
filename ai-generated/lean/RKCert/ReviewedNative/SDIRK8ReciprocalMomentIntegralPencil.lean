module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPivot
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCross
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Integral heads retain the actual field-valued supported pencil
under arbitrary common rebases. The two middle clocks and the edge
are never presumed integral. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

structure IntegralPencil (T : ValuationSubring K) (x : T) (c4 c5 edge : K) where
  l0 : Head4 T
  l1 : Head4 T
  r0 : Head4 T
  r1 : Head4 T
  paid : Realized (x:K) c4 c5 edge (l0.map T.subtype) (l1.map T.subtype)
    (r0.map T.subtype) (r1.map T.subtype)

namespace IntegralPencil
variable {T : ValuationSubring K} {x : T} {c4 c5 edge : K}

def leftRebase (p : IntegralPencil T x c4 c5 edge) (a b c d : T) :
    IntegralPencil T x c4 c5 edge where
  l0:=Head4.comb a p.l0 b p.l1
  l1:=Head4.comb c p.l0 d p.l1
  r0:=p.r0
  r1:=p.r1
  paid:=by
    simp only [Head4.map_comb]
    exact realized_left_rebase p.paid (a:K) (b:K) (c:K) (d:K)

def rightRebase (p : IntegralPencil T x c4 c5 edge) (a b c d : T) :
    IntegralPencil T x c4 c5 edge where
  l0:=p.l0
  l1:=p.l1
  r0:=Head4.comb a p.r0 b p.r1
  r1:=Head4.comb c p.r0 d p.r1
  paid:=by
    simp only [Head4.map_comb]
    exact realized_right_rebase p.paid (a:K) (b:K) (c:K) (d:K)

theorem gate (p : IntegralPencil T x c4 c5 edge) (nx : (x:K)≠0) :
    zRead x p.l0 p.l1 p.r0 p.r1=Vec3.zero := by
  have e:=map_zRead T.subtype x p.l0 p.l1 p.r0 p.r1
  change _ = zRead (x:K) (p.l0.map T.subtype) (p.l1.map T.subtype) (p.r0.map T.subtype) (p.r1.map T.subtype) at e
  rw [realized_zero p.paid nx] at e
  apply Vec3.eq_fields
  · exact Subtype.ext (congrArg Vec3.u e)
  · exact Subtype.ext (congrArg Vec3.v e)
  · exact Subtype.ext (congrArg Vec3.w e)

theorem scaled_clocks (p : IntegralPencil T x c4 c5 edge) :
    (x:K)*c4*((crossDen (readPair p.l0 p.r0) (readPair p.l0 p.r1):T):K)=
      ((crossNum x (readPair p.l0 p.r0) (readPair p.l0 p.r1):T):K) ∧
    (x:K)*c5*((crossDen (readPair p.l0 p.r0) (readPair p.l1 p.r0):T):K)=
      ((crossNum x (readPair p.l0 p.r0) (readPair p.l1 p.r0):T):K) := by
  change (x:K)*c4*T.subtype (crossDen (readPair p.l0 p.r0) (readPair p.l0 p.r1))=
    T.subtype (crossNum x (readPair p.l0 p.r0) (readPair p.l0 p.r1)) ∧
    (x:K)*c5*T.subtype (crossDen (readPair p.l0 p.r0) (readPair p.l1 p.r0))=
      T.subtype (crossNum x (readPair p.l0 p.r0) (readPair p.l1 p.r0))
  simp only [map_crossDen,map_crossNum,map_readPair]
  exact realized_scaled_clocks p.paid

/-- Fit both strict pivots by unit quotients in T. The residue
values are the literal ratios, retained for each subsequent jet. -/
theorem pivot_coefficients (p : IntegralPencil T x c4 c5 edge)
    (live : IsLocalRing.residue T (strictSlot x (readPair p.l0 p.r0))≠0) :
    ∃ lam k : T,
      strictSlot x (readPair p.l1 p.r0)=lam*strictSlot x (readPair p.l0 p.r0) ∧
      strictSlot x (readPair p.l0 p.r1)=k*strictSlot x (readPair p.l0 p.r0) ∧
      IsLocalRing.residue T lam=
        IsLocalRing.residue T (strictSlot x (readPair p.l1 p.r0))/
          IsLocalRing.residue T (strictSlot x (readPair p.l0 p.r0)) ∧
      IsLocalRing.residue T k=
        IsLocalRing.residue T (strictSlot x (readPair p.l0 p.r1))/
          IsLocalRing.residue T (strictSlot x (readPair p.l0 p.r0)) := by
  let h:=strictSlot x (readPair p.l0 p.r0)
  let a:=strictSlot x (readPair p.l1 p.r0)
  let b:=strictSlot x (readPair p.l0 p.r1)
  let lam:=unitQuotient T a h live
  let k:=unitQuotient T b h live
  have nh:=coe_ne_zero_of_residue_ne T h live
  refine ⟨lam,k,?_,?_,residue_unitQuotient T a h live,residue_unitQuotient T b h live⟩
  · apply Subtype.ext
    change (a:K)=(lam:K)*(h:K)
    rw [coe_unitQuotient T a h live,div_mul_cancel₀ _ nh]
  · apply Subtype.ext
    change (b:K)=(k:K)*(h:K)
    rw [coe_unitQuotient T b h live,div_mul_cancel₀ _ nh]

end IntegralPencil

/-- After exact common principal-power cancellation, a field
quotient is the integral quotient of its two paid residual factors. -/
theorem integral_quotient_after_power (T : ValuationSubring K)
    (x d n D N : T) (y : K) (k : ℕ)
    (nx : (x:K)≠0) (den : d=x^k*D) (num : n=x^k*N)
    (fit : y*(d:K)=(n:K)) (live : IsLocalRing.residue T D≠0) :
    ∃ w : T, (w:K)=y ∧ IsLocalRing.residue T w=IsLocalRing.residue T N/IsLocalRing.residue T D := by
  have ed:=congrArg T.subtype den
  have en:=congrArg T.subtype num
  simp only [map_mul,map_pow] at ed en
  change y*T.subtype d=T.subtype n at fit
  rw [ed,en] at fit
  change y*((x:K)^k*(D:K))=(x:K)^k*(N:K) at fit
  have eq : y*(D:K)=(N:K):=by
    apply mul_left_cancel₀ (pow_ne_zero k nx)
    linear_combination fit
  refine ⟨unitQuotient T N D live,?_,residue_unitQuotient T N D live⟩
  rw [coe_unitQuotient]
  exact (div_eq_iff (coe_ne_zero_of_residue_ne T D live)).2 eq.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
