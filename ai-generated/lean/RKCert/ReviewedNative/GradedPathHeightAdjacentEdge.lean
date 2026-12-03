module

public import RKCert.ReviewedNative.GradedPathHeightSingletonCensus

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b : I→R} {H : ℕ}
variable (D : Profile N b H)

theorem edge_on_tight_walk {n : ℕ} {i : I} (walk : Steps N b n i) (tight : D.level i+n=H)
    (k : ℕ) (lo : D.level i≤k) (up : k<H) :
    ∃ x y,D.active x ∧ D.level x=k ∧ D.active y ∧ D.level y=k+1 ∧ N y x≠0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨j,tap,w⟩:=walk
    obtain ⟨aj,lim⟩:=D.steps_bound w
    obtain ⟨ai,rise⟩:=D.raises j i aj tap
    by_cases eq : D.level i=k
    · exact ⟨i,j,ai,eq,aj,by omega,tap⟩
    · exact ih w (by omega) (by omega)

theorem edge_at_level {i : I} (walk : Steps N b H i) (k : ℕ) (up : k<H) :
    ∃ x y,D.active x ∧ D.level x=k ∧ D.active y ∧ D.level y=k+1 ∧ N y x≠0 := by
  have h:=(D.steps_bound walk).2
  exact D.edge_on_tight_walk walk (by omega) k (by omega) up

theorem two_census_cover [Fintype I] {r : ℕ} {a t : I} (num : D.census r=2) (ne : a≠t)
    (aa : D.active a) (la : D.level a=r) (at' : D.active t) (lt' : D.level t=r)
    {j : I} (aj : D.active j) (lj : D.level j=r) : j=a ∨ j=t := by
  classical
  have inside : ({a,t} : Finset I)⊆D.fiber r:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with e|e
    · subst i; simp [fiber,aa,la]
    · have e':i=t:=Finset.mem_singleton.mp e
      subst i; simp [fiber,at',lt']
  have size : (D.fiber r).card≤({a,t} : Finset I).card:=by
    change D.census r≤_
    simp [num,ne]
  have hj : j∈D.fiber r:=by simp [fiber,aj,lj]
  rw [←Finset.eq_of_subset_of_card_le inside size] at hj
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hj

end RKResearch.Certified.GradedPathHeight.Profile
