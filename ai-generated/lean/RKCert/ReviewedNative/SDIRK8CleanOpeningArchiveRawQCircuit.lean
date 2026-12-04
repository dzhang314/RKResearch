module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerOriginal
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveEvaluation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Individual raw cofactors of the already checked integral
pencil. Only the signed column deletion is new; the existing
cells, bilinear rows and determinants are reused. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open ArchiveQ0.ExteriorPencil.ConstantColumns

def archiveIntegralCircuitRows (u : ℤ) : Fin 3→Bi Circuit :=
  let p:=blockC u cellsStrict
  ![fourC (minorC p),fourC (polarC (blockC u cellsMass) p),
    fourC (polarC (blockC u cellsClock) p)]

def deletedCircuit (r : Fin 3→Bi Circuit) (i : Fin 4) : Circuit :=
  let col (f : Bi Circuit→Circuit):=Segre.get f (r 0) (r 1) (r 2)
  let a:=col Bi.zz
  let b:=col Bi.xz
  let c:=col Bi.zx
  let d:=col Bi.xx
  (![detC b c d,negC (detC a c d),detC a b d,negC (detC a b c)] : Fin 4→Circuit) i

def archiveRawQCircuit (u : ℤ) (i : Fin 4) : Circuit :=
  .mul (intC 4096) (deletedCircuit (archiveIntegralCircuitRows u) i)

private theorem rows_circuit_value {R : Type*} [CommRing R]
    (g v : R) (u : ℤ) (i : Fin 3) :
    biValue g v (archiveIntegralCircuitRows u i)=integralRows g (u:R) v i := by
  fin_cases i <;> simp [archiveIntegralCircuitRows,integralRows,four_minor,four_polar,block_value]

private theorem deleted_circuit_value {R : Type*} [CommRing R]
    (g v : R) (r : Fin 3→Bi Circuit) (i : Fin 4) :
    value g v (deletedCircuit r i)=archiveDeletedColumns (fun j=>biValue g v (r j)) i := by
  fin_cases i <;> simp [deletedCircuit,archiveDeletedColumns,detC,negC,value,
    IntegerPolyRootReplay.eval,biValue,Segre.get,Segre.det]

theorem archive_raw_Q_circuit_value {R : Type*} [CommRing R]
    (g v : R) (u : ℤ) (i : Fin 4) :
    value g v (archiveRawQCircuit u i)=(4096:R)*archiveDeletedColumns (integralRows g (u:R) v) i := by
  have e : (fun j=>biValue g v (archiveIntegralCircuitRows u j))=integralRows g (u:R) v :=
    funext (rows_circuit_value g v u)
  change value g v (intC 4096)*value g v (deletedCircuit (archiveIntegralCircuitRows u) i)=_
  rw [deleted_circuit_value,e]
  simp [intC,value,IntegerPolyRootReplay.eval]

/-- Descend the previously verified characteristic-zero scale
through an injection. No reduction of a characteristic-zero
tableau into the residue ring is asserted. -/
theorem archive_raw_Q_circuit_of_injective {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (f : R→+*K) (inj : Function.Injective f) (g v : R) (ng : f g≠0) (u : ℤ) (i : Fin 4) :
    archivedRawClockCofactors g (u:R) v i=value g v (archiveRawQCircuit u i) := by
  apply inj
  rw [archive_raw_cofactor_map,map_value,map_intCast,archive_raw_Q_circuit_value,
    archive_clock_cofactor_scale _ _ _ ng]
  norm_num

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
