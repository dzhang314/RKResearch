module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalClockSlots
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawGate
import Mathlib.Tactic.Ring

@[expose] public section

/-! Historical guard and content fits are compared in the coefficient
domain; only then may the resulting equations be evaluated at a
vertical center. The recorded q and S identities remain premises. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model (rawGate raw_gate_map gateOf reduced_gate_scale)

variable {R : Type*} [CommRing R]

def historicalGuard (g u v : R) : R :=
  g^4*rearGuard u*rearGuard v

theorem historical_reduced_cofactor_read [IsDomain R] (g u v χ : R) (q : Fin 4→R)
    (guard : g^2*rearGuard u*rearGuard v≠0)
    (fit : ∀i,historicalRawCofactors g u v i=historicalGuard g u v*(χ*q i)) :
    reducedCofactors g u v (archiveRawNormalizedR g u v)=fun i=>g^2*(χ*q i) := by
  funext i
  apply mul_left_cancel₀ guard
  have raw := congrFun (archive_raw_reduced_factor g u v) i
  calc
    _=archivedRawClockCofactors g u v i := raw.symm
    _=historicalGuard g u v*(χ*q i) := by
      rw [←historical_raw_cofactors_read]
      exact fit i
    _=_ := by
      unfold historicalGuard
      ring

theorem historical_raw_gate_read [IsDomain R] (g u v χ cS S : R) (q : Fin 4→R)
    (guard : g^2*rearGuard u*rearGuard v≠0)
    (fit : ∀i,historicalRawCofactors g u v i=historicalGuard g u v*(χ*q i))
    (gateFit : gateOf (fun i=>χ*q i)=historicalGuard g u v*(cS*S)) :
    rawGate g u v=g^6*(cS*S) := by
  have qr:=historical_reduced_cofactor_read g u v χ q guard fit
  have sc : gateOf (fun i=>g^2*(χ*q i))=(g^2)^2*gateOf (fun i=>χ*q i) := by
    simp only [gateOf]
    ring
  have raw:=reduced_gate_scale g u v (archiveRawNormalizedR g u v)
  rw [qr,sc,gateFit] at raw
  change (g^2)^2*(historicalGuard g u v*(cS*S))=
    (g^2*rearGuard u*rearGuard v)*rawGate g u v at raw
  apply mul_left_cancel₀ guard
  calc
    _=(g^2)^2*(historicalGuard g u v*(cS*S)) := raw.symm
    _=_ := by
      unfold historicalGuard
      ring

/-- The target need not satisfy any guard: the cancellation was in
the coefficient domain, not after evaluating at the center. -/
theorem historical_raw_gate_read_map [IsDomain R] {T : Type*} [CommRing T] (f : R→+*T)
    (g u v χ cS S : R) (q : Fin 4→R) (guard : g^2*rearGuard u*rearGuard v≠0)
    (fit : ∀i,historicalRawCofactors g u v i=historicalGuard g u v*(χ*q i))
    (gateFit : gateOf (fun i=>χ*q i)=historicalGuard g u v*(cS*S)) :
    rawGate (f g) (f u) (f v)=(f g)^6*(f cS*f S) := by
  simpa only [raw_gate_map,map_pow,map_mul] using
    congrArg f (historical_raw_gate_read g u v χ cS S q guard fit gateFit)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
