module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.TwoReverseOneForwardZeroPool

open Lean.Grind

/-- Both cubic dispositions give the same centered ordinary contrast
    on a fixed head/clean pair. The true raw-clock sums are kept
    separate from the two class sums. -/
theorem cleanResidue {K : Type} [CommRing K]
    (r t q w wh wc gp eta : K)
    (hpool : wc+wh=0) (hprofile : q=(r-t)*w)
    (hbary : wh*w*((r-t)*gp)=eta) :
    wc*q*gp = -eta := by
  grind only

/-- A rightmost retained pivot row only combines earlier original
    instrument rows, so a strictly future inserted donor reads zero. -/
theorem rightmostCausal {K : Type} [Zero K]
    (a : Nat → Nat → K)
    (tri : ∀ i j, i < j → a i j = 0)
    (i r j : Nat) (hir : i ≤ r) (hrj : r < j) : a i j = 0 :=
  tri i j (Nat.lt_of_le_of_lt hir hrj)

end RKResearch.DIRK14.M5.TwoReverseOneForwardZeroPool

#print axioms RKResearch.DIRK14.M5.TwoReverseOneForwardZeroPool.cleanResidue
#print axioms RKResearch.DIRK14.M5.TwoReverseOneForwardZeroPool.rightmostCausal
