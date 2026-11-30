module
public import SDIRKSevenActualAnchorGate
public import SDIRKSevenFiniteFractionBridge

@[expose] public section

/-! # Three residue unit tapes are sufficient for the actual mixed chart -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch.FiniteFreeResidueLift

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The only finite values demanded by both original-tableau theorems.
Their computations use the same physical fixed clocks and cardinal
offsets as the native anchored model. -/
def anchorGateValues (z v : K) : Fin 3→K :=
  ![mixedCenterT z v,
    anchorDeltaAlpha z v (spectralCenterLeft z v) (spectralCenterRight z v) (fixedRear z v),
    anchorDet z v (spectralCenterLeft z v) (spectralCenterRight z v) (fixedRear z v)]

omit [CharZero K] in
theorem spectralAnchorGate_of_value_nonzero (z v : K)
    (h : ∀ i : Fin 3,anchorGateValues z v i≠0) : SpectralAnchorGate z v :=
  ⟨h 0,h 1,h 2⟩

omit [CharZero K] in
/-- A concrete tape checker need only exhibit the exact read of each
listed expression, a residue tape with explicit checked inverses, and a
unit for each final value. No exact evaluation itself is reduced. -/
theorem spectralAnchorGate_of_unit_tapes
    {A B ι : Type*} [CommRing A] [CommRing B]
    (ev : A→+*K) (red : A→+*B)
    (detect : ∀ a : A,IsUnit (red a)→ev a≠0)
    (x : ι→K) (r : ι→B) (var : ∀ i,JointFraction ev red (x i) (r i))
    (z v : K) (expr : Fin 3→FractionExpr ι) (read : Fin 3→B)
    (hVal : ∀ i,FractionExpr.exactValue x (expr i)=anchorGateValues z v i)
    (hRead : ∀ i,FractionExpr.ResidueRead r (expr i) (read i))
    (unit : ∀ i,IsUnit (read i)) : SpectralAnchorGate z v := by
  apply spectralAnchorGate_of_value_nonzero z v
  intro i
  rw [←hVal i]
  exact FractionExpr.nonzero_of_unit_tape ev red var detect (hRead i) (unit i)

#print axioms spectralAnchorGate_of_unit_tapes

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
