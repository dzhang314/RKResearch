module
public import ERK12LatestClockProjectionKernel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- Precisely the literal retained coordinates; no ordinal of any
living coordinate has been changed. -/
def latestRetainedRows (S : Finset (Fin s)) (c h : Fin s→K) : Finset (Fin s) :=
  Finset.univ.filter (fun i=>i∉S ∨ latestClockRep S c h (c i)=some i)

theorem mem_latestRetainedRows {S : Finset (Fin s)} {c h : Fin s→K} {i : Fin s} :
    i∈latestRetainedRows S c h ↔ i∉S ∨ latestClockRep S c h (c i)=some i := by
  simp [latestRetainedRows]

/-- The projected image is precisely the coordinate space on the
retained physical rows. This establishes the linear width of the
one-step quotient without any rooted-order transfer. -/
theorem latestClockProjection_range_iff (S : Finset (Fin s)) (c h v : Fin s→K) :
    v∈(latestClockProjection S c h).range ↔
      ∀ i∉latestRetainedRows S c h,v i=0 := by
  classical
  constructor
  · rintro ⟨w,rfl⟩ i removed
    have inS : i∈S := by
      by_contra out
      exact removed (mem_latestRetainedRows.mpr (Or.inl out))
    have notRep : latestClockRep S c h (c i)≠some i :=
      fun live=>removed (mem_latestRetainedRows.mpr (Or.inr live))
    rw [latestClockProjection_at,ite_eq_left inS,ite_eq_right notRep]
  · intro onlyKept
    refine ⟨v,?_⟩
    ext i
    rw [latestClockProjection_at]
    by_cases inS : i∈S
    · rw [ite_eq_left inS]
      by_cases kept : latestClockRep S c h (c i)=some i
      · rw [ite_eq_left kept]
        have hi := (mem_localActiveFibre.mp (latestClockRep_member kept)).2.2
        have mass : clockCharge (maskH S h) c v (c i)=h i*v i := by
          rw [clockCharge,row_apply,dotProduct,Finset.sum_eq_single i]
          · simp [maskH,clockPart,inS]
          · intro j _ diff
            by_cases jS : j∈S
            · by_cases cj : c j=c i
              · have removed : j∉latestRetainedRows S c h := by
                  intro live
                  rcases mem_latestRetainedRows.mp live with off | same
                  · exact off jS
                  · rw [cj,kept] at same
                    exact diff (Option.some.inj same).symm
                simp [clockPart,cj,onlyKept j removed]
              · simp [clockPart,cj]
            · simp [maskH,jS]
          · simp
        rw [mass,←mul_assoc,inv_mul_cancel₀ hi,one_mul]
      · rw [ite_eq_right kept]
        exact (onlyKept i (fun live=>(mem_latestRetainedRows.mp live).elim (fun off=>off inS) kept)).symm
    · rw [ite_eq_right inS]

theorem latestClockProjection_strictly_fewer_if_nontrivial
    (S : Finset (Fin s)) (c h : Fin s→K) (nontrivial : (latestClockProjection S c h).ker≠⊥) :
    (latestRetainedRows S c h).card<s := by
  classical
  have proper : latestRetainedRows S c h≠Finset.univ := by
    intro all
    apply nontrivial
    apply le_antisymm _ bot_le
    intro v hker
    rw [Submodule.mem_bot]
    have range : v∈(latestClockProjection S c h).range :=
      (latestClockProjection_range_iff S c h v).mpr (fun i out=>
        (out (by rw [all];exact Finset.mem_univ _)).elim)
    obtain ⟨w,rfl⟩ := range
    have z : latestClockProjection S c h (latestClockProjection S c h w)=0 := hker
    rwa [latestClockProjection_idempotent] at z
  have lt : latestRetainedRows S c h ⊂ Finset.univ :=
    lt_of_le_of_ne (Finset.subset_univ _) proper
  simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_lt_card lt

#print axioms latestClockProjection_range_iff
#print axioms latestClockProjection_strictly_fewer_if_nontrivial

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
