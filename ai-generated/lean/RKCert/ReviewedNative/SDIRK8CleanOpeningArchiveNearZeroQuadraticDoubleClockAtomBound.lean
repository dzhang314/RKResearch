module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockRadicalBound
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockHighTwoTape

@[expose] public section

/-! Six indexed signed digits of one original clock atom.
Each input uses the same getD default zero as the stock
raw tape. This first guard is for the singleton band 18. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock
open IntegerPolyRootReplay (ZP)

def quadraticDoubleAtomSlotsGuard (p : ZP) : Bool :=
  (List.finRange 6).all (fun j => decide ((p.getD j.val 0).natAbs≤(2:ℕ)^77))

theorem quadratic_double_checked_atom_slot {p : ZP}
    (h : quadraticDoubleAtomSlotsGuard p=true) (j : Fin 6) :
    (p.getD j.val 0).natAbs≤(2:ℕ)^77 := by
  change (List.finRange 6).all (fun j => decide ((p.getD j.val 0).natAbs≤(2:ℕ)^77))=true at h
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))

theorem quadratic_double_checked_atom_tape_bound {p : ZP}
    (h : quadraticDoubleAtomSlotsGuard p=true) (j : Fin 6) :
    (quadraticDoubleTapeAtom p j).weightedAbs≤(2:ℕ)^77 := by
  change (QuadraticDoubleZ4.ofInt (p.getD j.val 0)).weightedAbs≤(2:ℕ)^77
  rw [QuadraticDoubleZ4.weightedAbs_ofInt]
  exact quadratic_double_checked_atom_slot h j

theorem quadratic_double_high18_atom_guard :
    quadraticDoubleAtomSlotsGuard quadraticDoubleHigh18=true := by decide

/-- The band guard is by reference to its stock singleton;
there is no second arithmetic decision. -/
theorem quadratic_double_high18_band_guard :
    SymmetricSource.q18.all quadraticDoubleAtomSlotsGuard=true := by
  have q : SymmetricSource.q18=[quadraticDoubleHigh18] := rfl
  simp only [q,List.all_cons,List.all_nil,quadratic_double_high18_atom_guard,Bool.true_and]

theorem quadratic_double_high18_tape_input_le (j : Fin 6) :
    (quadraticDoubleLiteralHigh18Tape j).weightedAbs≤(2:ℕ)^77 :=
  quadratic_double_checked_atom_tape_bound quadratic_double_high18_atom_guard j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
