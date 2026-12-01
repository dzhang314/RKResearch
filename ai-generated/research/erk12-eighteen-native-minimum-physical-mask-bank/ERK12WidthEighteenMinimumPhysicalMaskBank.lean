module
public import ERK12WidthEighteenMinimumThreeMaskPlacement
public import ERK12WidthEighteenMinimumTwoUnitCoreCensus
public import ERK12WidthEighteenMinimumNoDeadSource

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

theorem coordinate_mem_score_of_index {S : Finset (Fin 18)} {i : Fin 18} (inside : i∈S) :
    coordinate (K:=K) i∈scoreSpace K S := by
  apply mem_score_space.mpr
  intro j no
  have ne : j≠i := fun e=>no (e.symm ▸ inside)
  simp [coordinate,ne]

/-- Assemble the original chronological source bank from either
actual two-unit core shape. No member is permitted to be a dead
column (ordinary raw and weighted unit cuts are separate). -/
theorem actual_minimum_concrete_uniform_mask_bank
    (strict : ∀ i k, i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    {t j : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (P : MinimumProtectedAligned A b t)
    (earlier : j< t) (bj : b j≠0) (cj : nodes A j=1)
    {U : Submodule K (Fin 18→ K)} (hasPair : Prop)
    (form : U=scoreSpace K (minimumSilentRawSites A b)⊔
      (if hasPair then K∙minimumUnitPairMask K j t else ⊥))
    (count : (minimumSilentRawSites A b).card+(if hasPair then 1 else 0)=3)
    (readEq : ∀ u∈U,u t=u j) :
    ∃ bank : MinimumThreeMaskBank A U,
      ∀ i,live U i ↔ i∈minimumSilentRawSites A b ∨ (hasPair ∧ (i=j∨i=t)) := by
  classical
  let S := minimumSilentRawSites A b
  let R := scoreSpace K S
  let s := minimumUnitPairMask K j t
  let L : Submodule K (Fin 18→ K) := if hasPair then K∙s else ⊥
  let src := if hasPair then insert j S else S
  have uj : j∉S := fun yes=>bj ((mem_minimumSilentRawSites j).mp yes).2.1
  have ut : t∉S := fun yes=>last.live ((mem_minimumSilentRawSites t).mp yes).2.1
  have sValue (i : Fin 18) : s i=if i=j∨i=t then 1 else 0 :=
    minimum_unit_pair_mask_at (ne_of_lt earlier)
  have srcMem (i : Fin 18) : i∈src ↔ i∈S∨(hasPair∧i=j) := by
    by_cases yes : hasPair <;> simp [src,yes,or_comm]
  have sCard : src.card=3 := by
    by_cases yes : hasPair
    · simpa only [src,if_pos yes,Finset.card_insert_of_notMem uj] using count
    · simpa only [src,if_neg yes,add_zero] using count
  have into : R≤ U := by rw [form]; exact le_sup_left
  have lInto : L≤ U := by rw [form]; exact le_sup_right
  have vPair (yes : hasPair) : s∈U :=
    lInto (by rw [show L=K∙s from if_pos yes]; exact Submodule.mem_span_singleton_self _)
  have liveIff (i : Fin 18) : live U i ↔ i∈S∨(hasPair∧(i=j∨i=t)) := by
    constructor
    · rintro ⟨u,hu,nz⟩
      by_contra! no
      rw [form] at hu
      change u∈R⊔L at hu
      obtain ⟨a,ar,d,dl,rfl⟩ := Submodule.mem_sup.mp hu
      have av := mem_score_space.mp ar i no.1
      have dv : d i=0 := by
        by_cases yes : hasPair
        · have notMatch := no.2 yes
          rw [show L=K∙s from if_pos yes] at dl
          obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp dl
          simp [sValue i,notMatch]
        · rw [show L=⊥ from if_neg yes,Submodule.mem_bot] at dl
          simp [dl]
      exact nz (by simp [Pi.add_apply,av,dv])
    · rintro (raw|⟨yes,hit⟩)
      · exact ⟨coordinate i,into (coordinate_mem_score_of_index raw),by simp [coordinate]⟩
      · exact ⟨s,vPair yes,by rw [sValue,if_pos hit]; exact one_ne_zero⟩
  let u (i : Fin 18) := if hasPair∧i=j then s else coordinate (K:=K) i
  let e := scorePad S (1:Fin 18→ K)+(if hasPair then s else 0)
  have eMem : e∈U := U.add_mem (into (score_pad_mem_score_space S 1)) (by
    by_cases yes : hasPair
    · rw [if_pos yes]; exact vPair yes
    · rw [if_neg yes]; exact U.zero_mem)
  have eVals (i : Fin 18) : e i=if live U i then 1 else 0 := by
    have h := liveIff i
    rw [h]
    change scorePad S (1:Fin 18→ K) i+(if hasPair then s else 0) i=_
    rw [score_pad_at,Pi.one_apply]
    by_cases yes : hasPair
    · rw [if_pos yes,sValue i]
      by_cases raw : i∈S
      · have off : ¬(i=j∨i=t) := by
          rintro (rfl|rfl)
          · exact uj raw
          · exact ut raw
        simp [raw,yes,off]
      · simp [raw,yes]
    · simp [yes]
  have c0 : nodes A 0=0 := by
    have zero (i : Fin 18) : A 0 i=0 := strict 0 i (Fin.zero_le _)
    simp [nodes,Matrix.mulVec,dotProduct,zero]
  have j0 : j≠0 := by
    intro eq
    rw [eq,c0] at cj
    exact zero_ne_one cj
  have uLast : mat A (coordinate (K:=K) t)=0 := by
    funext i
    change row (A i) (coordinate (K:=K) t)=0
    rw [row_coordinate,P.lastPhysical]
    exact strict _ _ (Fin.le_last _)
  have earlyT (i : Fin 18) (inS : i∈S) : i< Fin.last 17 := by
    apply lt_of_le_of_ne (Fin.le_last _)
    intro e'
    have it : i=t := e'.trans P.lastPhysical.symm
    exact ut (it ▸ inS)
  let bank : MinimumThreeMaskBank A U := {
    sources := src
    card := sCard
    beforeTerminal := fun i hi=>by
      rcases (srcMem i).mp hi with raw|⟨_,rfl⟩
      · exact earlyT i raw
      · rwa [←P.lastPhysical]
    originNot := by
      intro inSrc
      rcases (srcMem 0).mp inSrc with raw|⟨_,eq⟩
      · exact ((mem_minimumSilentRawSites 0).mp raw).1 rfl
      · exact j0 eq.symm
    mask := u
    maskMem := fun i hi=>by
      rcases (srcMem i).mp hi with raw|hit
      · have no : ¬(hasPair∧i=j) := fun eq=>uj (eq.2 ▸ raw)
        rw [show u i=coordinate (K:=K) i from if_neg no]
        exact into (coordinate_mem_score_of_index raw)
      · rw [show u i=s from if_pos hit]
        exact vPair hit.1
    maskBefore := fun i hi k ki=>by
      by_cases hit : hasPair∧i=j
      · rw [show u i=s from if_pos hit,sValue]
        have kj : k≠j := by rw [hit.2] at ki; exact ne_of_lt ki
        have kt : k≠t := by rw [hit.2] at ki; exact ne_of_lt (ki.trans earlier)
        exact if_neg (by simp [kj,kt])
      · rw [show u i=coordinate (K:=K) i from if_neg hit]
        simp [coordinate,ne_of_lt ki]
    maskUsed := fun i hi=>by
      intro dead
      by_cases hit : hasPair∧i=j
      · rw [show u i=s from if_pos hit] at dead
        change mat A (coordinate (K:=K) j+coordinate t)=0 at dead
        rw [map_add,uLast,add_zero] at dead
        exact actual_minimum_dead_nonterminal_unit_column_false strict ho last D j (ne_of_lt earlier) cj dead
      · rw [show u i=coordinate (K:=K) i from if_neg hit] at dead
        have raw := (srcMem i).mp hi |>.resolve_right hit
        exact actual_width_eighteen_dead_raw_column_false strict ho i
          ((mem_minimumSilentRawSites i).mp raw).2.1 dead
    measure := fun v hv all=>by
      funext i
      by_cases covered : live U i
      · rcases (liveIff i).mp covered with raw|⟨yes,hits⟩
        · exact all i ((srcMem i).mpr (Or.inl raw))
        · rcases hits with ij|it
          · exact all i ((srcMem i).mpr (Or.inr ⟨yes,ij⟩))
          · rw [it]
            exact (readEq v hv).trans (all j ((srcMem j).mpr (Or.inr ⟨yes,rfl⟩)))
      · exact val_eq_zero_of_not_live covered hv
    coveredBeforeTerminal := fun i hi covered=>by
      rcases (liveIff i).mp covered with raw|⟨yes,hits⟩
      · exact (srcMem i).mpr (Or.inl raw)
      · rcases hits with ij|it
        · exact (srcMem i).mpr (Or.inr ⟨yes,ij⟩)
        · rw [it,P.lastPhysical] at hi
          exact (lt_irrefl _ hi).elim
    indicator := e
    indicatorMem := eMem
    indicatorExact := eVals }
  exact ⟨bank,liveIff⟩

#print axioms actual_minimum_concrete_uniform_mask_bank

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
