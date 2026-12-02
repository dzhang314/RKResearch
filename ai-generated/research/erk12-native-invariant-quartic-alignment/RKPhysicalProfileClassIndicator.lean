module

public import RKCert.ReviewedNative.ClockBlockDetection

@[expose] public section

/-! # Exact physical observable-class indicators in a coordinate subalgebra -/
namespace RKResearch.Certified.Graded
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

/-- No choice of a numerical representative is required to define the
equivalence relation: all true vectors in the given space must agree. -/
def ProfileEq (V : Submodule K (Fin n → K)) (i j : Fin n) : Prop :=
  ∀ v∈V, v i=v j

theorem ProfileEq.refl {V : Submodule K (Fin n → K)} (i : Fin n) :
    ProfileEq V i i := fun _ _=>rfl

theorem ProfileEq.symm {V : Submodule K (Fin n → K)} {i j : Fin n}
    (h : ProfileEq V i j) : ProfileEq V j i := fun v hv=>(h v hv).symm

theorem ProfileEq.trans {V : Submodule K (Fin n → K)} {i j k : Fin n}
    (a : ProfileEq V i j) (b : ProfileEq V j k) : ProfileEq V i k :=
  fun v hv=>(a v hv).trans (b v hv)

noncomputable def profileIndicator (V : Submodule K (Fin n → K)) (i : Fin n) : Fin n → K := by
  classical
  exact fun k => if ProfileEq V k i then 1 else 0

theorem profileIndicator_of_eq {V : Submodule K (Fin n → K)} {i j : Fin n}
    (h : ProfileEq V j i) : profileIndicator V i j=1 := by
  classical
  simp [profileIndicator,h]

theorem profileIndicator_of_ne {V : Submodule K (Fin n → K)} {i j : Fin n}
    (h : ¬ProfileEq V j i) : profileIndicator V i j=0 := by
  classical
  simp [profileIndicator,h]

/-- Every exact actual equivalence class of a unital coordinate
subalgebra has its own 0/1 column in the same space. This only uses a
finite product of separating columns and works over any field. -/
theorem profileIndicator_mem {V : Submodule K (Fin n → K)}
    (one : (1 : Fin n → K) ∈ V)
    (closed : ∀ u∈V, ∀ v∈V, u*v∈V) (i : Fin n) :
    profileIndicator V i∈V := by
  classical
  have pick (j : Fin n) :
      ∃ v∈V, ¬ProfileEq V j i → v j≠v i := by
    by_cases h : ProfileEq V j i
    · exact ⟨0,V.zero_mem,fun bad=>(bad h).elim⟩
    · have hh : ∃ v∈V, v j≠v i := by
        by_contra! a
        exact h a
      obtain ⟨v,hv,b⟩ := hh
      exact ⟨v,hv,fun _=>b⟩
  choose v vIn vSep using pick
  let D (j : Fin n) (k : Fin n) : K := if v j k=v j i then 1 else 0
  have all (j : Fin n) : D j∈V := by
    have h := clock_function_mem (c:=v j)
      (fun u hu=>closed _ (vIn j) _ hu)
      (fun z => if z=v j i then 1 else 0) one
    simpa only [D,Pi.one_apply,mul_one] using h
  have paid (S : Finset (Fin n)) : (∏ j∈S,D j)∈V := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using one
    | @insert j T outside ih =>
      rw [Finset.prod_insert outside]
      exact closed _ (all j) _ ih
  have eq : (∏ j : Fin n,D j)=profileIndicator V i := by
    funext k
    rw [Finset.prod_apply]
    by_cases same : ProfileEq V k i
    · rw [profileIndicator_of_eq same]
      apply Finset.prod_eq_one
      intro j _
      simp [D,same _ (vIn j)]
    · rw [profileIndicator_of_ne same]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [D,vSep k same])
  rw [←eq]
  exact paid Finset.univ

#print axioms profileIndicator_mem

end RKResearch.Certified.Graded
