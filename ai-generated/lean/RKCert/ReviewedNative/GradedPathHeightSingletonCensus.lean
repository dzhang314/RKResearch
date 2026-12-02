module

public import RKCert.ReviewedNative.GradedPathHeightWindows
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Count singleton *height fibres* of a genuine profile; different
physical levels need not have different numerical abscissae. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped BigOperators
variable {I R : Type*} [Fintype I] [Zero R]
section Finite
variable {N : Matrix I I R} {b : I→R} {H : ℕ} (D : Profile N b H)

noncomputable def fiber (r : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i=>D.active i ∧ D.level i=r)
noncomputable def census (r : ℕ) : ℕ := (D.fiber r).card

theorem sum_census (n : ℕ) : ∑ r ∈ Finset.range n,D.census r≤Fintype.card I := by
  classical
  let act := Finset.univ.filter D.active
  have eq (r) : D.fiber r=act.filter (fun i=>D.level i=r) := by ext i; simp [fiber,act]
  simp only [census,eq]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_le_univ _

theorem pos_census (r : ℕ) (occ : ∃ i,D.active i ∧ D.level i=r) : 1≤D.census r := by
  classical
  obtain ⟨i,a,c⟩:=occ
  exact Finset.card_pos.mpr ⟨i,by simp [fiber,a,c]⟩

theorem one_census {r : ℕ} (h : D.census r=1) : ∃ j,D.Alone r j := by
  classical
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
  have mem : j∈D.fiber r := by rw [hj]; exact Finset.mem_singleton_self _
  obtain ⟨act,lev⟩ : D.active j ∧ D.level j=r := by simpa only [fiber,Finset.mem_filter,
    Finset.mem_univ,true_and] using mem
  refine ⟨j,act,lev,?_⟩
  intro i ai li
  have z : i∈D.fiber r := by simp [fiber,ai,li]
  rw [hj] at z
  exact Finset.mem_singleton.mp z
end Finite

theorem two_of_seven_levels {N : Matrix I I R} {b : I→R} (D : Profile N b 6)
    (width : Fintype.card I≤10) (occ : ∀ r,r≤6 → ∃ i,D.active i ∧ D.level i=r) :
    ∃ (a t : ℕ) (ia it : I),
      0<a ∧ a<t ∧ t<6 ∧
      D.Alone a ia ∧ D.Alone t it := by
  classical
  have bound := (D.sum_census 7).trans width
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at bound
  have occ0 := D.pos_census 0 (occ 0 (by decide))
  have occ1 := D.pos_census 1 (occ 1 (by decide))
  have occ2 := D.pos_census 2 (occ 2 (by decide))
  have occ3 := D.pos_census 3 (occ 3 (by decide))
  have occ4 := D.pos_census 4 (occ 4 (by decide))
  have occ5 := D.pos_census 5 (occ 5 (by decide))
  have occ6 := D.pos_census 6 (occ 6 (by decide))
  have counts : ∃ a t : ℕ,0<a ∧ a<t ∧ t<6 ∧ D.census a=1 ∧ D.census t=1 := by
    by_cases h1 : D.census 1=1
    · by_cases h2 : D.census 2=1
      · exact ⟨1,2,by decide,by decide,by decide,h1,h2⟩
      · by_cases h3 : D.census 3=1
        · exact ⟨1,3,by decide,by decide,by decide,h1,h3⟩
        · by_cases h4 : D.census 4=1
          · exact ⟨1,4,by decide,by decide,by decide,h1,h4⟩
          · by_cases h5 : D.census 5=1
            · exact ⟨1,5,by decide,by decide,by decide,h1,h5⟩
            · omega
    · by_cases h2 : D.census 2=1
      · by_cases h3 : D.census 3=1
        · exact ⟨2,3,by decide,by decide,by decide,h2,h3⟩
        · by_cases h4 : D.census 4=1
          · exact ⟨2,4,by decide,by decide,by decide,h2,h4⟩
          · by_cases h5 : D.census 5=1
            · exact ⟨2,5,by decide,by decide,by decide,h2,h5⟩
            · omega
      · by_cases h3 : D.census 3=1
        · by_cases h4 : D.census 4=1
          · exact ⟨3,4,by decide,by decide,by decide,h3,h4⟩
          · by_cases h5 : D.census 5=1
            · exact ⟨3,5,by decide,by decide,by decide,h3,h5⟩
            · omega
        · by_cases h4 : D.census 4=1
          · by_cases h5 : D.census 5=1
            · exact ⟨4,5,by decide,by decide,by decide,h4,h5⟩
            · omega
          · omega
  obtain ⟨a,t,pos,gat,up,ha,ht⟩ := counts
  obtain ⟨ia,ua⟩ := D.one_census ha
  obtain ⟨it,ut⟩ := D.one_census ht
  exact ⟨a,t,ia,it,pos,gat,up,ua,ut⟩

theorem four_of_eight_levels {N : Matrix I I R} {b : I→R} (D : Profile N b 7)
    (width : Fintype.card I≤10) (occ : ∀ r,r≤7 → ∃ i,D.active i ∧ D.level i=r) :
    ∃ (a k l d : ℕ) (ia ik il id : I),
      0<a ∧ a<k ∧ k<l ∧ l<d ∧ d<7 ∧
      D.Alone a ia ∧ D.Alone k ik ∧ D.Alone l il ∧ D.Alone d id := by
  classical
  have bound := (D.sum_census 8).trans width
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at bound
  have occ0 := D.pos_census 0 (occ 0 (by decide))
  have occ1 := D.pos_census 1 (occ 1 (by decide))
  have occ2 := D.pos_census 2 (occ 2 (by decide))
  have occ3 := D.pos_census 3 (occ 3 (by decide))
  have occ4 := D.pos_census 4 (occ 4 (by decide))
  have occ5 := D.pos_census 5 (occ 5 (by decide))
  have occ6 := D.pos_census 6 (occ 6 (by decide))
  have occ7 := D.pos_census 7 (occ 7 (by decide))
  have counts : ∃ a k l d : ℕ,0<a ∧ a<k ∧ k<l ∧ l<d ∧ d<7 ∧ D.census a=1 ∧ D.census k=1 ∧ D.census l=1 ∧ D.census d=1 := by
    by_cases h1 : D.census 1=1
    · by_cases h2 : D.census 2=1
      · by_cases h3 : D.census 3=1
        · by_cases h4 : D.census 4=1
          · exact ⟨1,2,3,4,by decide,by decide,by decide,by decide,by decide,h1,h2,h3,h4⟩
          · by_cases h5 : D.census 5=1
            · exact ⟨1,2,3,5,by decide,by decide,by decide,by decide,by decide,h1,h2,h3,h5⟩
            · by_cases h6 : D.census 6=1
              · exact ⟨1,2,3,6,by decide,by decide,by decide,by decide,by decide,h1,h2,h3,h6⟩
              · omega
        · by_cases h4 : D.census 4=1
          · by_cases h5 : D.census 5=1
            · exact ⟨1,2,4,5,by decide,by decide,by decide,by decide,by decide,h1,h2,h4,h5⟩
            · by_cases h6 : D.census 6=1
              · exact ⟨1,2,4,6,by decide,by decide,by decide,by decide,by decide,h1,h2,h4,h6⟩
              · omega
          · by_cases h5 : D.census 5=1
            · by_cases h6 : D.census 6=1
              · exact ⟨1,2,5,6,by decide,by decide,by decide,by decide,by decide,h1,h2,h5,h6⟩
              · omega
            · omega
      · by_cases h3 : D.census 3=1
        · by_cases h4 : D.census 4=1
          · by_cases h5 : D.census 5=1
            · exact ⟨1,3,4,5,by decide,by decide,by decide,by decide,by decide,h1,h3,h4,h5⟩
            · by_cases h6 : D.census 6=1
              · exact ⟨1,3,4,6,by decide,by decide,by decide,by decide,by decide,h1,h3,h4,h6⟩
              · omega
          · by_cases h5 : D.census 5=1
            · by_cases h6 : D.census 6=1
              · exact ⟨1,3,5,6,by decide,by decide,by decide,by decide,by decide,h1,h3,h5,h6⟩
              · omega
            · omega
        · by_cases h4 : D.census 4=1
          · by_cases h5 : D.census 5=1
            · by_cases h6 : D.census 6=1
              · exact ⟨1,4,5,6,by decide,by decide,by decide,by decide,by decide,h1,h4,h5,h6⟩
              · omega
            · omega
          · omega
    · by_cases h2 : D.census 2=1
      · by_cases h3 : D.census 3=1
        · by_cases h4 : D.census 4=1
          · by_cases h5 : D.census 5=1
            · exact ⟨2,3,4,5,by decide,by decide,by decide,by decide,by decide,h2,h3,h4,h5⟩
            · by_cases h6 : D.census 6=1
              · exact ⟨2,3,4,6,by decide,by decide,by decide,by decide,by decide,h2,h3,h4,h6⟩
              · omega
          · by_cases h5 : D.census 5=1
            · by_cases h6 : D.census 6=1
              · exact ⟨2,3,5,6,by decide,by decide,by decide,by decide,by decide,h2,h3,h5,h6⟩
              · omega
            · omega
        · by_cases h4 : D.census 4=1
          · by_cases h5 : D.census 5=1
            · by_cases h6 : D.census 6=1
              · exact ⟨2,4,5,6,by decide,by decide,by decide,by decide,by decide,h2,h4,h5,h6⟩
              · omega
            · omega
          · omega
      · by_cases h3 : D.census 3=1
        · by_cases h4 : D.census 4=1
          · by_cases h5 : D.census 5=1
            · by_cases h6 : D.census 6=1
              · exact ⟨3,4,5,6,by decide,by decide,by decide,by decide,by decide,h3,h4,h5,h6⟩
              · omega
            · omega
          · omega
        · omega
  obtain ⟨a,k,l,d,pos,gak,gkl,gld,up,ha,hk,hl,hd⟩ := counts
  obtain ⟨ia,ua⟩ := D.one_census ha
  obtain ⟨ik,uk⟩ := D.one_census hk
  obtain ⟨il,ul⟩ := D.one_census hl
  obtain ⟨id,ud⟩ := D.one_census hd
  exact ⟨a,k,l,d,ia,ik,il,id,pos,gak,gkl,gld,up,ua,uk,ul,ud⟩

end RKResearch.Certified.GradedPathHeight.Profile
