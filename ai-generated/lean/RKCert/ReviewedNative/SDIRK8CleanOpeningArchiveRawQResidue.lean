module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQCircuit
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! The integer-polynomial instance supplies the actual raw
cofactors to the residue ring. The fraction field is only an
injective bridge used before reduction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial IntegerPolyRootReplay.Kronecker
open ArchiveQ0.ExteriorPencil.ConstantColumns

theorem archive_raw_Q_circuit_g1_int (u : ℤ) (i : Fin 4) :
    archivedRawClockCofactors (1:ℤ[X]) (u:ℤ[X]) X i=
      value (1:ℤ[X]) X (archiveRawQCircuit u i) := by
  let K:=FractionRing (ℤ[X])
  let f:=algebraMap (ℤ[X]) K
  have inj : Function.Injective f := IsFractionRing.injective (ℤ[X]) K
  let _ : CharZero K := ⟨by
    intro a b h
    apply (Nat.cast_injective (R:=ℤ[X]))
    apply inj
    simpa only [map_natCast] using h⟩
  have live : f (1:ℤ[X])≠0 := by rw [map_one]; exact one_ne_zero
  exact archive_raw_Q_circuit_of_injective f inj 1 X live u i

theorem archive_raw_Q_circuit_g1_1031 (i : Fin 4) :
    archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 X i=
      value (1:(ZMod 1031)[X]) X (archiveRawQCircuit 559 i) := by
  let f:=mapRingHom (Int.castRingHom (ZMod 1031))
  have hx : f (X:ℤ[X])=(X:(ZMod 1031)[X]) := by simp [f]
  have e:=congrArg f (archive_raw_Q_circuit_g1_int 559 i)
  rw [archive_raw_cofactor_map,map_value,map_one,map_intCast,hx] at e
  simpa only [Int.cast_ofNat] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
