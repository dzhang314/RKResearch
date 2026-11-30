module
public import ERK12WidthEighteenRetainedSharpStep
public import ERK12WidthEighteenSharpInvariantCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def sharpDeletedAxisLift (Q : SharpPaidRetraction A b) (i : Fin 18) : Fin 18 → K :=
  coordinate (K:=K) i-Q.project (coordinate (K:=K) i)

theorem sharp_deleted_axis_reads_at_omission
    (Q : SharpPaidRetraction A b) (i : Fin 18) {j : Fin 18} (notKept : j ∉ Q.kept) :
    sharpDeletedAxisLift Q i j=coordinate (K:=K) i j := by
  simp only [sharpDeletedAxisLift,Pi.sub_apply,Q.support _ _ notKept,sub_zero]

theorem sharp_deleted_axis_lift_invariant_core
    (Q : SharpPaidRetraction A b) {i : Fin 18} (nonOrigin : i≠0) :
    sharpDeletedAxisLift Q i ∈ sharpRawAnchoredBalanced A b := by
  apply mem_sharpRawAnchoredBalanced.mpr
  refine ⟨⟨?_,?_⟩,fun z=>?_⟩
  · change diag b (coordinate i-Q.project (coordinate i))=0
    rw [map_sub,Q.weight,sub_self]
  · have q0 : Q.project (coordinate (K:=K) i) 0=0 := by
      apply Q.chronological
      intro j le
      have j0 : j=0 := le_antisymm le (Fin.zero_le j)
      have ni : j≠i := fun e=>nonOrigin (e.symm.trans j0)
      simp [coordinate,ni]
    simp only [sharpDeletedAxisLift,Pi.sub_apply,q0,sub_zero]
    simp [coordinate,Ne.symm nonOrigin]
  · change clockCharge (quadraticSeed A b) (reflectedClock A)
      (coordinate i-Q.project (coordinate i)) z=0
    rw [←clockPoolForm_apply]
    simp only [map_sub,clockPoolForm_apply,Q.pool,sub_self]

/-- Deleted-axis lifts have their original chronological zero on
every row before the omitted coordinate. The monotone latest-representative
direction is literal in the original indexing. -/
theorem sharp_deleted_axis_lift_late (Q : SharpPaidRetraction A b) (i : Fin 18) :
    LateAt i.val (sharpDeletedAxisLift Q i) := by
  intro j early
  have ne : j≠i := fun e=>Nat.ne_of_lt early (congrArg Fin.val e)
  have q : Q.project (coordinate (K:=K) i) j=0 := by
    apply Q.chronological
    intro k le
    have lower : (k:ℕ) ≤ (j:ℕ) := le
    have strict : (k:ℕ) < (i:ℕ) := lower.trans_lt early
    have off : k≠i := fun e=>Nat.ne_of_lt strict (congrArg Fin.val e)
    simp [coordinate,off]
  rw [sharpDeletedAxisLift,Pi.sub_apply,q,sub_zero]
  simp [coordinate,ne]

#print axioms sharp_deleted_axis_reads_at_omission
#print axioms sharp_deleted_axis_lift_invariant_core
#print axioms sharp_deleted_axis_lift_late

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
