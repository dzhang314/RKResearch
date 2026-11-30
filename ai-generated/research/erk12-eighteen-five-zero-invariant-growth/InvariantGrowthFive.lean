module

public import Init

@[expose] public section

namespace RKResearch.ERK12InvariantGrowthFive

/-- If a scalar input functional and its claimed advance factor,
its paid identity descends to a compressed operator even when
the removed column direction need not be invariant. -/
theorem scalarFactoring {Old New K : Type} (pi : Old → New)
    (sectionMap : New → Old) (a : Old → Old) (v w : Old → K)
    (v' w' : New → K) (hv : ∀ x, v x = v' (pi x))
    (hw : ∀ x, w x = w' (pi x)) (hsec : ∀ x, pi (sectionMap x) = x)
    (paid : ∀ x, v (a x) = w x) (x : New) :
    v' (pi (a (sectionMap x))) = w' x := by
  rw [← hv, paid, hw, hsec]

theorem earlyRevealReimbursement (earlyRows k r l m : Nat)
    (he : 14 ≤ earlyRows+l+m) (hk : k+r+l+m ≤ 5) :
    8+r ≤ earlyRows-k-1 := by omega

theorem constantMustBeSeen (r n models foreign : Nat)
    (hn : n = r+2) (hm : models ≤ 5) (hf : foreign ≤ n) :
    models+foreign < 8+r := by omega

theorem headOnlyAfterOpenings (r n model foreign : Nat)
    (hn : n = r+2) (hm : model = 5) (hf : model+foreign ≤ n) :
    r ≥ 3 ∧ foreign ≤ r-3 := by omega

#print axioms scalarFactoring
#print axioms earlyRevealReimbursement
#print axioms constantMustBeSeen
#print axioms headOnlyAfterOpenings

end RKResearch.ERK12InvariantGrowthFive
