module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalGuardBridge
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawGateTensorPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact content-free q and S representatives for the historical
guard fits. The cofactor quotient consists of stock polynomial
shifts; the unprimitive Segre gate is the already checked symmetric
tensor. No coefficient list for q or S is fitted here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial RegularClock RegularClock.KroneckerSource ArchiveQ0
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model (rawGate gateOf reduced_gate_scale raw_gate_tensor_polynomial)

variable {R : Type*} [CommRing R]

def historicalUnprimitiveGate (g u v : R) : R :=
  (2:R)^46*7^4*tensorValue g (u+v) (u*v) SymmetricSource.coefficients

theorem raw_gate_as_historical_unprimitive (g u v : R) :
    rawGate g u v=g^6*historicalUnprimitiveGate g u v := by
  rw [raw_gate_tensor_polynomial]
  unfold historicalUnprimitiveGate
  ring

theorem canonical_historical_cofactor_fit (u v : R) (i : Fin 4) :
    historicalRawCofactors (X:R[X]) (C u) (C v) i=
      historicalGuard (X:R[X]) (C u) (C v)*polynomialQuotient u v i := by
  rw [historical_raw_cofactors_read]
  exact archive_polynomial_cofactor_factor_unconditional u v i

private theorem rear_guard_C (u : R) :
    rearGuard (C u:R[X])=C (rearGuard u) := by
  simp only [rearGuard,map_pow,map_sub,map_mul,map_one,map_ofNat]

theorem canonical_historical_formal_fits [IsDomain R] (u v : R)
    (hu : rearGuard u≠0) (hv : rearGuard v≠0) :
    let g : R[X]:=X
    let q:=polynomialQuotient u v
    g^2*rearGuard (C u)*rearGuard (C v)≠0 ∧
      (∀i,historicalRawCofactors g (C u) (C v) i=historicalGuard g (C u) (C v)*q i) ∧
      gateOf q=historicalGuard g (C u) (C v)*historicalUnprimitiveGate g (C u) (C v) := by
  let g : R[X]:=X
  let U : R[X]:=C u
  let V : R[X]:=C v
  let q:=polynomialQuotient u v
  let S:=historicalUnprimitiveGate g U V
  have gx : g≠0 := Polynomial.X_ne_zero
  have gu : rearGuard U≠0 := by
    change rearGuard (C u:R[X])≠0
    rw [rear_guard_C]
    exact C_ne_zero.mpr hu
  have gv : rearGuard V≠0 := by
    change rearGuard (C v:R[X])≠0
    rw [rear_guard_C]
    exact C_ne_zero.mpr hv
  have guard : g^2*rearGuard U*rearGuard V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 gx) gu) gv
  have eqQ (i : Fin 4) :
      historicalRawCofactors g U V i=historicalGuard g U V*q i :=
    canonical_historical_cofactor_fit u v i
  have eqQ' (i : Fin 4) :
      historicalRawCofactors g U V i=historicalGuard g U V*((1:R[X])*q i) := by
    simpa only [one_mul] using eqQ i
  have read : reducedCofactors g U V (archiveRawNormalizedR g U V)=fun i=>g^2*q i := by
    simpa only [one_mul] using historical_reduced_cofactor_read g U V (1:R[X]) q guard eqQ'
  have scale : gateOf (fun i=>g^2*q i)=g^4*gateOf q := by
    simp only [gateOf]
    ring
  have raw : gateOf (reducedCofactors g U V (archiveRawNormalizedR g U V))=
      (g^2*rearGuard U*rearGuard V)*rawGate g U V :=
    reduced_gate_scale g U V (archiveRawNormalizedR g U V)
  rw [read,scale,raw_gate_as_historical_unprimitive] at raw
  refine ⟨guard,eqQ,?_⟩
  change gateOf q=historicalGuard g U V*S
  apply mul_left_cancel₀ (pow_ne_zero 4 gx)
  calc
    _=(g^2*rearGuard U*rearGuard V)*(g^6*S) := raw
    _=_ := by
      unfold historicalGuard
      ring

private theorem clean_rear_guard_ne_zero [IsDomain R] [CharZero R] (u : R)
    (clean : u^2=1+2*u) : rearGuard u≠0 := by
  have u0 : u≠0 := by
    intro dead
    rw [dead] at clean
    norm_num at clean
  have u1 : u-1≠0 := by
    intro dead
    have one : u=1 := sub_eq_zero.mp dead
    rw [one] at clean
    norm_num at clean
  have u2 : u-2≠0 := by
    intro dead
    have two : u=2 := sub_eq_zero.mp dead
    rw [two] at clean
    norm_num at clean
  unfold rearGuard
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 u0) (pow_ne_zero 2 u1)) u2

private theorem rear_guard_one_plus_X_ne_zero [IsDomain R] :
    rearGuard (1+X:R[X])≠0 := by
  have first : (1+X:R[X])≠0 := by
    intro dead
    have at_zero := congrArg (fun p : R[X]=>p.eval 0) dead
    exact one_ne_zero (by simpa only [eval_add,eval_one,eval_X,add_zero,eval_zero] using at_zero)
  have last : ((X:R[X])-1)≠0 := by
    intro dead
    have at_zero := congrArg (fun p : R[X]=>p.eval 0) dead
    exact (neg_ne_zero.mpr one_ne_zero) (by simpa only [eval_sub,eval_one,eval_X,zero_sub,eval_zero] using at_zero)
  have eq : rearGuard (1+X:R[X])=(1+X)^3*X^2*(X-1) := by
    unfold rearGuard
    ring
  rw [eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 first) (pow_ne_zero 2 Polynomial.X_ne_zero)) last

/-- In the inner polynomial ring the variable is the puncture, and
in the outer ring it is the diagonal. All guard premises hold
before either evaluates; no guard is assumed at the center. -/
theorem canonical_center_one_formal_fits [IsDomain R] [CharZero R] (u : R)
    (clean : u^2=1+2*u) :
    let U : R[X]:=C u
    let V : R[X]:=1+X
    let g : Polynomial (Polynomial R):=X
    let q:=polynomialQuotient U V
    g^2*rearGuard (C U)*rearGuard (C V)≠0 ∧
      (∀i,historicalRawCofactors g (C U) (C V) i=historicalGuard g (C U) (C V)*q i) ∧
      gateOf q=historicalGuard g (C U) (C V)*historicalUnprimitiveGate g (C U) (C V) := by
  have gu : rearGuard (C u:R[X])≠0 := by
    rw [rear_guard_C]
    exact C_ne_zero.mpr (clean_rear_guard_ne_zero u clean)
  exact canonical_historical_formal_fits (C u:R[X]) (1+X) gu rear_guard_one_plus_X_ne_zero

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
