module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace RKCert.LinearFiltration

open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The least invariant subspace containing a seed subspace, formed by
taking the span of all finite words in the selected linear operators. -/
def operatorHull (G : Set (Module.End K V)) (U : Submodule K V) :
    Submodule K V :=
  Submodule.span K {x | ∃ w : List (Module.End K V), (∀ E∈w, E∈G) ∧
    ∃ u∈U, x=w.prod u}

theorem mem_operatorHull (G : Set (Module.End K V)) (U : Submodule K V)
    (w : List (Module.End K V)) (hw : ∀ E∈w,E∈G)
    {u : V} (hu : u∈U) : w.prod u∈operatorHull G U :=
  Submodule.subset_span ⟨w,hw,u,hu,rfl⟩

theorem le_operatorHull (G : Set (Module.End K V)) (U : Submodule K V) :
    U≤operatorHull G U := by
  intro u hu
  simpa using mem_operatorHull G U [] (by simp) hu

theorem operatorHull_invariant (G : Set (Module.End K V)) (U : Submodule K V)
    {E : Module.End K V} (he : E∈G) :
    operatorHull G U ≤ (operatorHull G U).comap E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,u,hu,rfl⟩
  change E (w.prod u)∈operatorHull G U
  simpa only [List.prod_cons,Module.End.mul_eq_comp,LinearMap.comp_apply] using
    mem_operatorHull G U (E::w) (by intro T hT; rcases List.mem_cons.mp hT with rfl|hT; exact he; exact hw T hT) hu

theorem operatorHull_le_of_invariant (G : Set (Module.End K V)) {U H : Submodule K V}
    (hUH : U≤H) (hInv : ∀ E∈G,H≤H.comap E) :
    operatorHull G U≤H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,u,hu,rfl⟩
  induction w with
  | nil => simpa using hUH hu
  | cons E w ih =>
    rw [List.prod_cons,Module.End.mul_eq_comp,LinearMap.comp_apply]
    exact hInv E (hw E (by simp)) (ih (by intro T hT; exact hw T (by simp [hT])))

/-- If a graded filtration is closed under one extra operator at the next
grade, a plateau contains the entire operator hull of any earlier grade. -/
theorem operatorHull_le_of_plateau (G : Set (Module.End K V))
    (F : ℕ→Submodule K V) (hm : Monotone F)
    (hs : ∀ n E, E∈G → F n≤(F (n+1)).comap E)
    {j n : ℕ} (hjn : j≤n) (he : F n=F (n+1)) :
    operatorHull G (F j)≤F n :=
  operatorHull_le_of_invariant G (hm hjn) (by intro E hE; simpa only [←he] using hs n E hE)

/-- The dimension grows by at least one at each grade until the rank
of the invariant hull of the initial space has been reached. -/
theorem rank_growth (G : Set (Module.End K V)) (F : ℕ→Submodule K V)
    (hm : Monotone F) (hs : ∀ n E, E∈G → F n≤(F (n+1)).comap E)
    (j k : ℕ) :
    min (finrank K (operatorHull G (F j))) (finrank K (F j)+k)≤
      finrank K (F (j+k)) := by
  let r := finrank K (operatorHull G (F j))
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : r≤finrank K (F (j+k))
    · exact (min_le_left _ _).trans (h.trans (Submodule.finrank_mono (hm (by omega))))
    · have ht : F (j+k)<F (j+k+1) := by
        refine lt_of_le_of_ne (hm (by omega)) ?_
        intro he
        exact h (Submodule.finrank_mono (operatorHull_le_of_plateau G F hm hs (by omega) he))
      have hstep := Submodule.finrank_lt_finrank_of_lt ht
      rw [show j+(k+1)=j+k+1 by omega]
      change min r (finrank K (F j)+(k+1))≤_
      change min r (finrank K (F j)+k)≤_ at ih
      omega

/-- If every primitive costs at most d grades, apply the same rank
argument to the filtration sampled every d grades. -/
theorem rank_growth_stride (G : Set (Module.End K V)) (F : ℕ→Submodule K V)
    (hm : Monotone F) (d : ℕ) (hs : ∀ n E, E∈G → F n≤(F (n+d)).comap E)
    (j k : ℕ) :
    min (finrank K (operatorHull G (F j))) (finrank K (F j)+k)≤
      finrank K (F (j+k*d)) := by
  let P : ℕ→Submodule K V := fun n=>F (j+n*d)
  have hm' : Monotone P := by
    intro a b hab
    exact hm (Nat.add_le_add_left (Nat.mul_le_mul_right d hab) j)
  have hs' (n : ℕ) (E : Module.End K V) (he : E∈G) :
      P n≤(P (n+1)).comap E := by
    change F (j+n*d)≤(F (j+(n+1)*d)).comap E
    rw [Nat.add_mul,one_mul,←Nat.add_assoc]
    exact hs _ E he
  have h := rank_growth G P hm' hs' 0 k
  change min (finrank K (operatorHull G (F (j+0*d)))) (finrank K (F (j+0*d))+k)≤finrank K (F (j+(0+k)*d)) at h
  rw [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at h
  exact h

/-- A complete cyclic sequence in the seed hull forces it to be the
whole ambient space. This is only a special case of operator growth. -/
theorem operatorHull_eq_top_of_independent_powers (G : Set (Module.End K V))
    (U : Submodule K V) {D : Module.End K V} (hD : D∈G) {v : V} (hv : v∈U)
    (n : ℕ) (hn : finrank K V≤n)
    (hcyc : LinearIndependent K (fun i : Fin n => (D^i.val) v)) :
    operatorHull G U=⊤ := by
  let H := operatorHull G U
  have hx (n : ℕ) : (D^n) v∈H := by
    induction n with
    | zero => simpa using le_operatorHull G U hv
    | succ n ih =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      exact operatorHull_invariant G U hD ih
  let x : Fin n→H := fun i=>⟨(D^i.val) v,hx _⟩
  have h : LinearIndependent K (H.subtype ∘ x) := hcyc
  have hd := (LinearIndependent.of_comp H.subtype h).fintype_card_le_finrank
  simp only [Fintype.card_fin] at hd
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (hn.trans hd))

theorem operatorHull_eq_top_of_cyclic (G : Set (Module.End K V))
    (U : Submodule K V) {D : Module.End K V} (hD : D∈G) {v : V} (hv : v∈U)
    (hcyc : LinearIndependent K (fun i : Fin (finrank K V) => (D^i.val) v)) :
    operatorHull G U=⊤ :=
  operatorHull_eq_top_of_independent_powers G U hD hv _ le_rfl hcyc

theorem strict_of_hull_top (G : Set (Module.End K V)) (F : ℕ→Submodule K V)
    (hm : Monotone F) (hs : ∀ n E, E∈G → F n≤(F (n+1)).comap E)
    (j : ℕ) (ht : operatorHull G (F j)=⊤) (hp : F j≠⊤) : F j<F (j+1) := by
  refine lt_of_le_of_ne (hm (by omega)) ?_
  intro he
  apply hp
  apply top_unique
  rw [←ht]
  exact operatorHull_le_of_plateau G F hm hs le_rfl he

/-- A saturated hull is an equivalent to the full cyclicity hypothesis for
rank-growth purposes. It can be generated by several operators. -/
theorem rank_growth_of_hull_top (G : Set (Module.End K V)) (F : ℕ→Submodule K V)
    (hm : Monotone F) (hs : ∀ n E, E∈G → F n≤(F (n+1)).comap E)
    (j k : ℕ) (ht : operatorHull G (F j)=⊤) :
    min (finrank K V) (finrank K (F j)+k)≤finrank K (F (j+k)) := by
  have h := rank_growth G F hm hs j k
  rw [ht,finrank_top] at h
  exact h

/-- Words of bounded length, including the empty word. Unlike an ambient
filtration, these spaces are generated by exactly the selected operators. -/
def wordSpace (G : Set (Module.End K V)) (U : Submodule K V) (n : ℕ) :
    Submodule K V :=
  Submodule.span K {x | ∃ w : List (Module.End K V), w.length ≤ n ∧
    (∀ E∈w, E∈G) ∧ ∃ u∈U, x=w.prod u}

theorem wordSpace_mono (G : Set (Module.End K V)) (U : Submodule K V) :
    Monotone (wordSpace G U) := by
  intro n m h
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,hG,u,hu,rfl⟩
  exact Submodule.subset_span ⟨w,hw.trans h,hG,u,hu,rfl⟩

theorem wordSpace_zero (G : Set (Module.End K V)) (U : Submodule K V) :
    wordSpace G U 0 = U := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,hG,u,hu,rfl⟩
    have h : w=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [h] using hu
  · intro u hu
    exact Submodule.subset_span ⟨[],by simp,by simp,u,hu,by simp⟩

theorem wordSpace_le_hull (G : Set (Module.End K V)) (U : Submodule K V) (n : ℕ) :
    wordSpace G U n ≤ operatorHull G U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,hG,u,hu,rfl⟩
  exact mem_operatorHull G U w hG hu

theorem wordSpace_step (G : Set (Module.End K V)) (U : Submodule K V)
    (n : ℕ) (E : Module.End K V) (he : E∈G) :
    wordSpace G U n ≤ (wordSpace G U (n+1)).comap E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,hG,u,hu,rfl⟩
  change E (w.prod u)∈wordSpace G U (n+1)
  refine Submodule.subset_span ⟨E::w,by simp; omega,?_,u,hu,?_⟩
  · intro T ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact he
    · exact hG T ht
  · simp [Module.End.mul_eq_comp]

/-- The invariant hull is attained after at most the difference in ranks,
regardless of the number or nature of the generating operators. -/
theorem wordSpace_eq_hull (G : Set (Module.End K V)) (U : Submodule K V) {n : ℕ}
    (hn : finrank K (operatorHull G U) ≤ finrank K U+n) :
    wordSpace G U n = operatorHull G U := by
  have h := rank_growth G (wordSpace G U) (wordSpace_mono G U) (wordSpace_step G U) 0 n
  rw [wordSpace_zero,Nat.zero_add,min_eq_left hn] at h
  exact Submodule.eq_of_le_of_finrank_le (wordSpace_le_hull G U n) h

/-- A filtration need only propagate the words up to the paid grade,
not at all grades. -/
theorem wordSpace_le_paid (G : Set (Module.End K V)) (F : ℕ→Submodule K V)
    (hm : Monotone F) (j d n : ℕ)
    (hs : ∀ m<n, ∀ E∈G,F (j+m*d)≤(F (j+(m+1)*d)).comap E) :
    wordSpace G (F j) n≤F (j+n*d) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,hG,u,hu,rfl⟩
  have h : ∀ (w : List (Module.End K V)), w.length≤n →
      (∀ E∈w,E∈G) → w.prod u∈F (j+w.length*d) := by
    intro w
    induction w with
    | nil => intro _ _; simpa using hu
    | cons E w ih =>
      intro hw hG
      have hlt : w.length<n := by simpa using hw
      have hv := ih (by omega) (fun T ht=>hG T (List.mem_cons_of_mem E ht))
      have hv' := hs w.length hlt E (hG E (by simp)) hv
      change E (w.prod u)∈F (j+(w.length+1)*d) at hv'
      simpa only [List.prod_cons,Module.End.mul_eq_comp,LinearMap.comp_apply,List.length_cons] using hv'
  exact hm (Nat.add_le_add_left (Nat.mul_le_mul_right d hw) j) (h w hw hG)

theorem rank_growth_paid (G : Set (Module.End K V)) (F : ℕ→Submodule K V)
    (hm : Monotone F) (j d n : ℕ)
    (hs : ∀ m<n, ∀ E∈G,F (j+m*d)≤(F (j+(m+1)*d)).comap E) :
    min (finrank K (operatorHull G (F j))) (finrank K (F j)+n)≤
      finrank K (F (j+n*d)) := by
  have h := rank_growth G (wordSpace G (F j)) (wordSpace_mono G (F j))
    (wordSpace_step G (F j)) 0 n
  rw [wordSpace_zero,Nat.zero_add] at h
  exact h.trans (Submodule.finrank_mono (wordSpace_le_paid G F hm j d n hs))

theorem hull_le_paid (G : Set (Module.End K V)) (F : ℕ→Submodule K V)
    (hm : Monotone F) (j d n : ℕ)
    (hs : ∀ m<n, ∀ E∈G,F (j+m*d)≤(F (j+(m+1)*d)).comap E)
    (hn : finrank K (operatorHull G (F j))≤finrank K (F j)+n) :
    operatorHull G (F j)≤F (j+n*d) := by
  rw [←wordSpace_eq_hull G (F j) hn]
  exact wordSpace_le_paid G F hm j d n hs

end RKCert.LinearFiltration
