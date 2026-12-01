module
public import ERK12WidthEighteenGhostAnnihilatorMask

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] {s q : ℕ}

/-- Only a coordinate selector: this is not a modified RK weight row. -/
def scoreMaskWeights (S : Finset (Fin s)) : Fin s→K :=
  fun i=>if i∈S then 0 else 1

abbrev scoreSpace (K : Type*) [Field K] (S : Finset (Fin s)) : Submodule K (Fin s→K) :=
  ghostSpace (scoreMaskWeights (K:=K) S)

def scorePad (S : Finset (Fin s)) (v : Fin s→K) : Fin s→K :=
  diag (ghostIndicator (scoreMaskWeights S)) v

theorem score_pad_at (S : Finset (Fin s)) (v : Fin s→K) (i : Fin s) :
    scorePad S v i=if i∈S then v i else 0 := by
  rw [scorePad,ghostIndicator_row]
  by_cases has : i∈S <;> simp [scoreMaskWeights,ghostRestrictRow,has]

theorem mem_score_space {S : Finset (Fin s)} {v : Fin s→K} :
    v∈scoreSpace K S ↔ ∀ i∉S,v i=0 := by
  rw [scoreSpace,mem_ghostSpace]
  constructor
  · intro h i no
    simpa [scoreMaskWeights,no] using h i
  · intro h i
    by_cases has : i∈S
    · simp [scoreMaskWeights,has]
    · simp [scoreMaskWeights,has,h i has]

theorem score_space_rank (S : Finset (Fin s)) : finrank K (scoreSpace K S)=S.card := by
  have eq : physicalZeroSites (scoreMaskWeights (K:=K) S)=S := by
    ext i
    rw [mem_physicalZeroSites]
    by_cases has : i∈S <;> simp [scoreMaskWeights,has]
  change finrank K (ghostSpace (scoreMaskWeights (K:=K) S))=S.card
  rw [finrank_ghostSpace_eq_card,eq]

/-- Masking a column to the actual sites of a supported row does
not alter its original dot-product read. -/
theorem row_score_pad_eq {S : Finset (Fin s)} {w : Fin s→K}
    (support : w∈scoreSpace K S) (u : Fin s→K) :
    row w (scorePad S u)=row w u := by
  rw [scorePad,←row_diag,ghost_axis_mask_fixes_raw support]

/-- More actual scored sites than nominal coefficients guarantee
a nonzero physically supported annihilator row, independent of
clock distinctness. This is a finite-space existence theorem. -/
theorem exists_score_supported_nominal_annihilator
    (A : Matrix (Fin s) (Fin s) K) (S : Finset (Fin s)) (many : q+1<S.card) :
    ∃ w : Fin s→K,w∈scoreSpace K S ∧ w≠0 ∧ w∈annih (LinearMap.range (coeffEval A q)) := by
  let P := LinearMap.range (coeffEval A q)
  let G := scoreSpace K S
  let R := P.map (diag (ghostIndicator (scoreMaskWeights S)))
  let Z := G⊓annih R
  have rG : R≤G := by
    change (P.map (diag (ghostIndicator (scoreMaskWeights (K:=K) S))))≤G
    rintro _ ⟨v,_,rfl⟩
    exact ghost_axis_mask_image_is_raw (scoreMaskWeights S) v
  have rank := finrank_ghost_restricted_annihilator rG
  change finrank K Z+finrank K R=finrank K G at rank
  have g := score_space_rank (K:=K) S
  change finrank K G=S.card at g
  have Pdim : finrank K P≤q+1 :=
    (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun K)
  have Rdim := Submodule.finrank_map_le (diag (ghostIndicator (scoreMaskWeights S))) P
  change finrank K R≤finrank K P at Rdim
  have nb : Z≠⊥ := by
    intro e
    rw [e,finrank_bot] at rank
    omega
  obtain ⟨w,wZ,wn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  obtain ⟨wG,wR⟩ := Submodule.mem_inf.mp wZ
  refine ⟨w,wG,wn,mem_annih.mpr ?_⟩
  intro v hv
  have masked : scorePad S v∈R := by
    change diag (ghostIndicator (scoreMaskWeights S)) v∈P.map _
    exact Submodule.mem_map_of_mem hv
  rw [←row_score_pad_eq wG]
  exact mem_annih.mp wR _ masked

#print axioms row_score_pad_eq
#print axioms exists_score_supported_nominal_annihilator

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
