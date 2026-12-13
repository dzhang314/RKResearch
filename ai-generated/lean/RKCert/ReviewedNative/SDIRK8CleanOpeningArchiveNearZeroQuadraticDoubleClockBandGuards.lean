module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockAtomBound

@[expose] public section

/-! A band guard is a conjunction of the existing six-slot
atom guards. Completed band proofs are folded symbolically,
without re-evaluating any of their original digits. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticDoubleBandSlotsGuard (r : List ZP) : Bool :=
  r.all quadraticDoubleAtomSlotsGuard

def quadraticDoubleDeckSlotsGuard (rows : List (List ZP)) : Bool :=
  rows.all quadraticDoubleBandSlotsGuard

theorem quadratic_double_band_slots_append {p q : List ZP}
    (hp : quadraticDoubleBandSlotsGuard p=true) (hq : quadraticDoubleBandSlotsGuard q=true) :
    quadraticDoubleBandSlotsGuard (p++q)=true := by
  change p.all quadraticDoubleAtomSlotsGuard=true at hp
  change q.all quadraticDoubleAtomSlotsGuard=true at hq
  change (p++q).all quadraticDoubleAtomSlotsGuard=true
  simp only [List.all_append,hp,hq,Bool.true_and]

theorem quadratic_double_deck_slots_nil : quadraticDoubleDeckSlotsGuard []=true := rfl

theorem quadratic_double_deck_slots_cons {r : List ZP} {rows : List (List ZP)}
    (hr : quadraticDoubleBandSlotsGuard r=true) (hs : quadraticDoubleDeckSlotsGuard rows=true) :
    quadraticDoubleDeckSlotsGuard (r::rows)=true := by
  change rows.all quadraticDoubleBandSlotsGuard=true at hs
  change (r::rows).all quadraticDoubleBandSlotsGuard=true
  simp only [List.all_cons,hr,hs,Bool.true_and]

theorem quadratic_double_deck_slots_append {p q : List (List ZP)}
    (hp : quadraticDoubleDeckSlotsGuard p=true) (hq : quadraticDoubleDeckSlotsGuard q=true) :
    quadraticDoubleDeckSlotsGuard (p++q)=true := by
  change p.all quadraticDoubleBandSlotsGuard=true at hp
  change q.all quadraticDoubleBandSlotsGuard=true at hq
  change (p++q).all quadraticDoubleBandSlotsGuard=true
  simp only [List.all_append,hp,hq,Bool.true_and]

theorem quadratic_double_deck_slots_atom_bound {rows : List (List ZP)}
    (h : quadraticDoubleDeckSlotsGuard rows=true) (r : List ZP) (hr : r ∈ rows)
    (p : ZP) (hp : p ∈ r) (j : Fin 6) :
    (quadraticDoubleTapeAtom p j).weightedAbs≤(2:ℕ)^77 := by
  change rows.all quadraticDoubleBandSlotsGuard=true at h
  have hb := List.all_eq_true.mp h r hr
  change r.all quadraticDoubleAtomSlotsGuard=true at hb
  exact quadratic_double_checked_atom_tape_bound (List.all_eq_true.mp hb p hp) j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
