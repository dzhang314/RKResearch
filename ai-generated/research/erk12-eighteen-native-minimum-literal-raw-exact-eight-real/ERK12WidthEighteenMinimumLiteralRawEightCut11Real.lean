module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11Corrections
public import ERK12WidthEighteenMinimumLiteralRawEightCut11Chronology
public import ERK12RawEightTripleScalarExit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial CardinalPair QZeroSquare RawEightTriple
open scoped Matrix
noncomputable section

/-- Reflect the three original moment coefficients into the
unreflected numeric clock, putting back the integer scale of
the forward primitive tape. -/
private def reflectedTripleQuad (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![420*(p 0+p 1+p 2),-420*(p 1+2*p 2),420*p 2]

private theorem reflectedTripleQuad_eval (p : Fin 3 → ℝ) (x : ℝ) :
    evalQuad (reflectedTripleQuad p) x=420*(∑ k : Fin 3,(1-x)^k.val*p k) := by
  rw [Fin.sum_univ_three]
  change 420*(p 0+p 1+p 2)+(-420*(p 1+2*p 2))*x+(420*p 2)*x^2=
    420*((1-x)^0*p 0+(1-x)^1*p 1+(1-x)^2*p 2)
  ring

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- No literal exact-eight entirely raw real minimum chart can
have the actual third measured nonzero donor at ordinal 11.
All three forward reads follow original A, not an effective
quotient, and the sorted root grid is used only as labels. -/
theorem actual_real_minimum_literal_raw_eight_cut11_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=ℝ) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3 → Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11) :
    False := by
  classical
  obtain ⟨C⟩ := actual_raw_eight_cut11_chronology strict ho f6 last axis raw eight E cut
  obtain ⟨v,vP,vL⟩ := actual_minimum_literal_raw_eight_cut11_step_three_outside
    strict ho f6 last axis raw eight E cut
  obtain ⟨p,paid,γ,shape⟩ := actual_raw_eight_cut11_clipped_corrections
    strict ho f6 last axis raw eight E cut vP vL
  obtain ⟨z,mono,within,grid⟩ := fine_real_lobatto_grid
  obtain ⟨a,za⟩ := (grid _).mp C.firstRoot
  obtain ⟨d,zd⟩ := (grid _).mp C.secondRoot
  obtain ⟨e,ze⟩ := (grid _).mp C.thirdRoot
  have ad : a≠d := fun same=>C.firstSecond (za.symm.trans ((congrArg z same).trans zd))
  have ae : a≠e := fun same=>C.firstThird (za.symm.trans ((congrArg z same).trans ze))
  have de : d≠e := fun same=>C.secondThird (zd.symm.trans ((congrArg z same).trans ze))
  have root (j : Fin 5) : originalLobattoClockD (z j)=0 := (grid _).mpr ⟨j,rfl⟩
  have zNZ (j : Fin 5) : z j≠0 := by
    have h := root j
    intro hz
    rw [hz] at h
    norm_num [originalLobattoClockD] at h
  let q (i : Fin 18) := reflectedTripleQuad (p i)
  let w (j : Nat) := originalAllowedBlockMass A b (extendFive z j) v*
    (cardinalInput (extendFive z j)).eval (extendFive z j)
  have l (i : Fin 18) (bi : b i≠0) :
      q i 2=γ*jXD realOps (nodes A i) := by
    change 420*p i 2=_
    rw [shape i (Or.inr bi),jXD_actual]
    ring
  have exactRead (i : Fin 18) (il : b i≠0) (j k : Fin 5) (zi : z j=nodes A i)
      (unopened : ∀ r < i,(r=0 ∨ b r≠0) → nodes A r≠z k) :
      cPrim realOps (z k) (z j)= -w k.val*evalQuad (q i) (z k) := by
    have pRead := actual_raw_eight_cut11_causal_cardinal_correction strict ho f6 last axis raw
      paid (Or.inr il) (root k) unopened
    rw [triple_cPrim_actual,zi,pRead,show q i=reflectedTripleQuad (p i) from rfl,reflectedTripleQuad_eval]
    change _= -(originalAllowedBlockMass A b (extendFive z k.val) v*
      (cardinalInput (extendFive z k.val)).eval (extendFive z k.val))*_
    rw [extendFive_at]
    ring
  have Aread (j : Fin 5) :
      cPrim realOps (z j) (z a)= -w j.val*evalQuad (q C.first) (z j) := by
    apply exactRead C.first C.firstLive a j za
    intro i earlier allowed same
    exact zNZ j (same.symm.trans (C.beforeFirst i earlier allowed))
  have Bread (j : Fin 5) (ja : j≠a) :
      cPrim realOps (z j) (z d)= -w j.val*evalQuad (q C.second) (z j) := by
    apply exactRead C.second C.secondLive d j zd
    intro i earlier allowed same
    rcases C.beforeSecond i earlier allowed with h|h
    · exact zNZ j (same.symm.trans h)
    · exact ja (mono.injective (same.symm.trans (h.trans za.symm)))
  have Cread (j : Fin 5) (ja : j≠a) (jd : j≠d) :
      cPrim realOps (z j) (z e)= -w j.val*evalQuad (q (ix 2)) (z j) := by
    apply exactRead (ix 2) C.thirdLive e j ze
    intro i earlier allowed same
    rcases C.beforeThird i earlier allowed with h|h|h
    · exact zNZ j (same.symm.trans h)
    · exact ja (mono.injective (same.symm.trans (h.trans za.symm)))
    · exact jd (mono.injective (same.symm.trans (h.trans zd.symm)))
  have diagonal : cPrim realOps (z a) (z a)≠0 := by
    rw [triple_cPrim_actual]
    exact mul_ne_zero (by norm_num) (cardinal_input_primitive_nonzero _ _ (root a) (root a))
  have qNon : q C.first≠0 := by
    intro h
    apply diagonal
    rw [Aread a,h]
    simp [evalQuad]
  have topA : q C.first 2=γ*jXD realOps (z a) := by rw [za]; exact l _ C.firstLive
  have topB : q C.second 2=γ*jXD realOps (z d) := by rw [zd]; exact l _ C.secondLive
  have topC : q (ix 2) 2=γ*jXD realOps (z e) := by rw [ze]; exact l _ C.thirdLive
  exact real_paid_three_stage_reads_false within a d e ad ae de (q C.first) (q C.second) (q (ix 2)) w qNon
    (by rw [topA,topB]; ring) (by rw [topA,topC]; ring) Aread Bread Cread

#print axioms actual_real_minimum_literal_raw_eight_cut11_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
