module

public import ERK12WidthEighteenAffineLatePlacement

@[expose] public section

/-! # Exactly two literal earlier representatives in either affine chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Reverse
open scoped Classical

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K}

/-- A three-site feature containing penultimate but not terminal, or
a four-site feature containing both, has exactly two earlier positions.
The positions are returned in actual chronological order. -/
theorem affine_feature_two_earlier_sites {x : QuarticFeature A}
    (pIn : QuarticLabel A penultimate18=x)
    (size : (QuarticLabel A (Fin.last 17)=x → Fintype.card (QuarticSites A x)=4) ∧
      (QuarticLabel A (Fin.last 17)≠x → Fintype.card (QuarticSites A x)=3)) :
    ∃ a d : Fin 16, a<d ∧
      QuarticLabel A (pairIn a)=x ∧ QuarticLabel A (pairIn d)=x ∧
      ∀ i : Fin 18, QuarticLabel A i=x →
        i=pairIn a ∨ i=pairIn d ∨ i=penultimate18 ∨ i=Fin.last 17 := by
  classical
  let p := penultimate18
  let t := Fin.last 17
  let S := (Finset.univ : Finset (Fin 18)).filter (fun i=>QuarticLabel A i=x)
  let T := (S.erase p).erase t
  have mem (i : Fin 18) : i∈S ↔ QuarticLabel A i=x := by simp [S]
  have phys : Fintype.card (QuarticSites A x)=S.card :=
    Fintype.card_subtype (fun i : Fin 18=>QuarticLabel A i=x)
  have pS : p∈S := (mem p).mpr pIn
  have base : T.card=2 := by
    change ((S.erase p).erase t).card=2
    by_cases tIn : QuarticLabel A t=x
    · have tS := (mem t).mpr tIn
      have ti : t∈S.erase p := Finset.mem_erase.mpr ⟨by decide,tS⟩
      have c : S.card=4 := phys.symm.trans (size.1 tIn)
      rw [Finset.card_erase_of_mem ti,Finset.card_erase_of_mem pS,c]
    · have tOff : t∉S.erase p := fun h=>tIn ((mem t).mp (Finset.mem_erase.mp h).2)
      have c : S.card=3 := phys.symm.trans (size.2 tIn)
      rw [Finset.erase_eq_of_notMem tOff,Finset.card_erase_of_mem pS,c]
  obtain ⟨u,v,uv,e⟩ := Finset.card_eq_two.mp base
  have uT : u∈T := by simp [e]
  have vT : v∈T := by simp [e]
  have get (i : Fin 18) (it : i∈T) : i.val<16 ∧ QuarticLabel A i=x := by
    have tNot := (Finset.mem_erase.mp it).1
    have pNot := (Finset.mem_erase.mp ((Finset.mem_erase.mp it).2)).1
    have nT : i.val≠17 := fun h=>tNot (Fin.ext h)
    have nP : i.val≠16 := fun h=>pNot (Fin.ext h)
    have lim := i.isLt
    exact ⟨by omega,(mem i).mp (Finset.mem_erase.mp ((Finset.mem_erase.mp it).2)).2⟩
  obtain ⟨ul,us⟩ := get u uT
  obtain ⟨vl,vs⟩ := get v vT
  let u' : Fin 16 := ⟨u.val,ul⟩
  let v' : Fin 16 := ⟨v.val,vl⟩
  have ue : pairIn u'=u := Fin.ext rfl
  have ve : pairIn v'=v := Fin.ext rfl
  have out (i : Fin 18) (hi : QuarticLabel A i=x) :
      i=pairIn u' ∨ i=pairIn v' ∨ i=p ∨ i=t := by
    by_cases ip : i=p
    · exact Or.inr (Or.inr (Or.inl ip))
    · by_cases it : i=t
      · exact Or.inr (Or.inr (Or.inr it))
      · have h : i∈T := Finset.mem_erase.mpr ⟨it,Finset.mem_erase.mpr ⟨ip,(mem i).mpr hi⟩⟩
        rw [e] at h
        have atTwo : i=u∨i=v := by simpa only [Finset.mem_insert,Finset.mem_singleton] using h
        rcases atTwo with eq|eq
        · exact Or.inl (eq.trans ue.symm)
        · exact Or.inr (Or.inl (eq.trans ve.symm))
  have ne : u'≠v' := fun h=>uv (ue.symm.trans ((congrArg pairIn h).trans ve))
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨u',v',h,ue.symm ▸ us,ve.symm ▸ vs,out⟩
  · refine ⟨v',u',h,ve.symm ▸ vs,ue.symm ▸ us,fun i hi=>?_⟩
    rcases out i hi with t₁|t₂|t₃
    · exact Or.inr (Or.inl t₁)
    · exact Or.inl t₂
    · exact Or.inr (Or.inr t₃)

#print axioms affine_feature_two_earlier_sites

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
