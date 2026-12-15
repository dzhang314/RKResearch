module

public import RKCert.ReviewedNative.GradedPathHeightWindows
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sort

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

/-- Every occupied height uses one coordinate, and every nonsingleton
height uses another. Removing the two ends leaves at least `k`
ordered singleton fibres when the width is at most `2*H-k`. -/
private theorem ordered_interior_singletons {N : Matrix I I R} {b : I→R}
    {H k : ℕ} (D : Profile N b H) (width : Fintype.card I+k≤2*H)
    (occ : ∀ r,r≤H → ∃ i,D.active i ∧ D.level i=r) :
    ∃ f : Fin k ↪o ℕ, ∀ j, 0<f j ∧ f j<H ∧ ∃ i,D.Alone (f j) i := by
  classical
  let singles := (Finset.range (H+1)).filter (fun r => D.census r=1)
  let tail := singles.erase 0
  let interior := tail.erase H
  have parts : singles.card + ((Finset.range (H+1)).filter (fun r => D.census r≠1)).card = H+1 := by
    simpa only [singles,Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.range (H+1)) (fun r => D.census r=1))
  have charge :
      (∑ r ∈ Finset.range (H+1), ((1:ℕ)+(if D.census r≠1 then 1 else 0))) ≤
        ∑ r ∈ Finset.range (H+1), D.census r := by
    apply Finset.sum_le_sum
    intro r hr
    have paid := D.pos_census r (occ r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
    by_cases e : D.census r=1
    · simp [e]
    · rw [ite_eq_left e]
      omega
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_one,Finset.card_range,
    ← Finset.card_filter (fun r => D.census r≠1) (Finset.range (H+1))] at charge
  have bound : H+1 + ((Finset.range (H+1)).filter (fun r => D.census r≠1)).card ≤ Fintype.card I :=
    charge.trans (D.sum_census (H+1))
  have drop0 : singles.card-1≤tail.card :=
    Finset.pred_card_le_card_erase (s:=singles) (a:=0)
  have dropH : tail.card-1≤interior.card :=
    Finset.pred_card_le_card_erase (s:=tail) (a:=H)
  have enough : k≤interior.card := by omega
  let f := interior.orderEmbOfCardLe enough
  refine ⟨f,?_⟩
  intro j
  have here : f j∈interior := Finset.orderEmbOfCardLe_mem interior enough j
  simp only [interior,tail,singles,Finset.mem_erase,Finset.mem_filter,Finset.mem_range] at here
  obtain ⟨neH,ne0,up,one⟩ := here
  exact ⟨by omega,by omega,D.one_census one⟩

theorem two_of_seven_levels {N : Matrix I I R} {b : I→R} (D : Profile N b 6)
    (width : Fintype.card I≤10) (occ : ∀ r,r≤6 → ∃ i,D.active i ∧ D.level i=r) :
    ∃ (a t : ℕ) (ia it : I),
      0<a ∧ a<t ∧ t<6 ∧
      D.Alone a ia ∧ D.Alone t it := by
  obtain ⟨f,h⟩ := D.ordered_interior_singletons (k:=2) (by omega) occ
  obtain ⟨a0,_,ia,ha⟩ := h 0
  obtain ⟨_,t6,it,ht⟩ := h 1
  exact ⟨f 0,f 1,ia,it,a0,f.strictMono (by decide : (0:Fin 2)<1),t6,ha,ht⟩

theorem four_of_eight_levels {N : Matrix I I R} {b : I→R} (D : Profile N b 7)
    (width : Fintype.card I≤10) (occ : ∀ r,r≤7 → ∃ i,D.active i ∧ D.level i=r) :
    ∃ (a k l d : ℕ) (ia ik il id : I),
      0<a ∧ a<k ∧ k<l ∧ l<d ∧ d<7 ∧
      D.Alone a ia ∧ D.Alone k ik ∧ D.Alone l il ∧ D.Alone d id := by
  obtain ⟨f,h⟩ := D.ordered_interior_singletons (k:=4) (by omega) occ
  obtain ⟨a0,_,ia,ha⟩ := h 0
  obtain ⟨_,_,ik,hk⟩ := h 1
  obtain ⟨_,_,il,hl⟩ := h 2
  obtain ⟨_,d7,id,hd⟩ := h 3
  exact ⟨f 0,f 1,f 2,f 3,ia,ik,il,id,a0,
    f.strictMono (by decide : (0:Fin 4)<1),
    f.strictMono (by decide : (1:Fin 4)<2),
    f.strictMono (by decide : (2:Fin 4)<3),d7,ha,hk,hl,hd⟩

end RKResearch.Certified.GradedPathHeight.Profile
