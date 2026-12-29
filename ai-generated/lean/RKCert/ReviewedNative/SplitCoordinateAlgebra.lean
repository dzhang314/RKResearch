module
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
namespace RKResearch.Certified.SplitCoordinateAlgebra

open scoped BigOperators
noncomputable section
open Classical

variable {K ι : Type*} [Field K]

/-- Any separating unital algebra of scalar coordinate functions on a
finite set contains the indicator of every coordinate. No infinite-field
or ordering assumption is needed. -/
theorem exists_indicator [Fintype ι] (U : Subalgebra K (ι→K))
    (sep : ∀ i j : ι, i≠j → ∃ u : U, u.val i≠u.val j) (i : ι) :
    ∃ u : U, ∀ j, u.val j=if j=i then 1 else 0 := by
  let S := Finset.univ.erase i
  have hsep (j : ↥S) : ∃ u : U, u.val i=1 ∧ u.val j.val=0 := by
    obtain ⟨v,hv⟩ := sep i j.val ((Finset.mem_erase.mp j.property).1.symm)
    let u : U := (algebraMap K U (v.val i-v.val j.val)⁻¹) *
      (v-algebraMap K U (v.val j.val))
    refine ⟨u,?_,?_⟩
    · change (v.val i-v.val j.val)⁻¹*(v.val i-v.val j.val)=1
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hv)
    · change (v.val i-v.val j.val)⁻¹*(v.val j.val-v.val j.val)=0
      rw [sub_self,mul_zero]
  choose f hf using hsep
  refine ⟨∏ j : ↥S,f j,fun j=>?_⟩
  let g : U→+*K := (Pi.evalRingHom (fun _ : ι=>K) j).comp U.val.toRingHom
  change g (∏ j : ↥S,f j)=_
  rw [map_prod]
  by_cases hj : j=i
  · subst j
    rw [ite_eq_left rfl]
    exact Finset.prod_eq_one fun k _=>(hf k).1
  · rw [ite_eq_right hj]
    let k : ↥S := ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (hf k).2

theorem eq_top_of_separates [Fintype ι] (U : Subalgebra K (ι→K))
    (sep : ∀ i j : ι, i≠j → ∃ u : U, u.val i≠u.val j) : U=⊤ := by
  choose e he using exists_indicator U sep
  apply top_unique
  intro v _
  let u : U := ∑ i, algebraMap K U (v i)*e i
  have hu : u.val=v := by
    funext j
    let g : U→+*K := (Pi.evalRingHom (fun _ : ι=>K) j).comp U.val.toRingHom
    change g (∑ i,algebraMap K U (v i)*e i)=v j
    rw [map_sum]
    rw [Finset.sum_eq_single j]
    · rw [map_mul]
      change v j*(e j).val j=v j
      rw [he j j,ite_eq_left rfl,mul_one]
    · intro i _ hne
      rw [map_mul]
      change v i*(e i).val j=0
      rw [he i j,ite_eq_right hne.symm,mul_zero]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  exact hu ▸ u.property

/-- Two coordinates are indistinguishable by the subalgebra. -/
def coordinateSetoid (U : Subalgebra K (ι→K)) : Setoid ι where
  r i j := ∀ u : U,u.val i=u.val j
  iseqv := ⟨fun _ _=>rfl,fun h u=>(h u).symm,fun h k u=>(h u).trans (k u)⟩

abbrev Blocks (U : Subalgebra K (ι→K)) := Quotient (coordinateSetoid U)

def blockOf (U : Subalgebra K (ι→K)) (i : ι) : Blocks U := Quotient.mk _ i

def blockEval (U : Subalgebra K (ι→K)) : U→ₐ[K] (Blocks U→K) where
  toFun u q := Quotient.liftOn q u.val (fun _ _ h=>h u)
  map_zero' := by funext q; induction q using Quotient.inductionOn; rfl
  map_one' := by funext q; induction q using Quotient.inductionOn; rfl
  map_add' u v := by funext q; induction q using Quotient.inductionOn; rfl
  map_mul' u v := by funext q; induction q using Quotient.inductionOn; rfl
  commutes' c := by funext q; induction q using Quotient.inductionOn; rfl

@[simp] theorem blockEval_blockOf (U : Subalgebra K (ι→K)) (u : U) (i : ι) :
    blockEval U u (blockOf U i)=u.val i := rfl

theorem blockEval_injective (U : Subalgebra K (ι→K)) :
    Function.Injective (blockEval U) := by
  intro u v h
  apply Subtype.ext
  funext i
  exact congrFun h (blockOf U i)

theorem blockEval_surjective [Finite ι] (U : Subalgebra K (ι→K)) :
    Function.Surjective (blockEval U) := by
  let _ := Fintype.ofFinite (Blocks U)
  apply (AlgHom.range_eq_top _).mp
  apply eq_top_of_separates
  intro i j hne
  induction i using Quotient.inductionOn with
  | _ i =>
    induction j using Quotient.inductionOn with
    | _ j =>
      have hn : ¬∀ u : U,u.val i=u.val j := fun h=>hne (Quotient.sound h)
      simp only [not_forall] at hn
      obtain ⟨u,hu⟩ := hn
      exact ⟨⟨blockEval U u,AlgHom.mem_range_self _ _⟩,hu⟩

/-- Every unital subalgebra of a finite power of a field is itself a
finite power of that field, canonically indexed by coordinate blocks. -/
def splitEquiv [Finite ι] (U : Subalgebra K (ι→K)) :
    U ≃ₐ[K] (Blocks U→K) :=
  AlgEquiv.ofBijective (blockEval U) ⟨blockEval_injective U,blockEval_surjective U⟩

/-- The coordinate factors retained after quotienting by an ideal. -/
def liveCoordinates (I : Ideal (ι→K)) : Set ι :=
  {i | I.map (Pi.evalRingHom (fun _ : ι=>K) i)=⊥}

theorem mem_ideal_iff_zero_live [Finite ι] (I : Ideal (ι→K)) (v : ι→K) :
    v∈I ↔ ∀ i : liveCoordinates I,v i.val=0 := by
  let e := Ideal.piOrderIso (R:=fun _ : ι=>K)
  have hI : Ideal.pi (fun i=>I.map (Pi.evalRingHom (fun _ : ι=>K) i))=I :=
    e.symm_apply_apply I
  constructor
  · intro hv i
    have hi : I.map (Pi.evalRingHom (fun _ : ι=>K) i.val)=⊥ := i.property
    have hm := Ideal.mem_map_of_mem (Pi.evalRingHom (fun _ : ι=>K) i.val) hv
    rw [hi] at hm
    exact Ideal.mem_bot.mp hm
  · intro hv
    rw [←hI,Ideal.mem_pi]
    intro i
    rcases Ideal.eq_bot_or_top (I.map (Pi.evalRingHom (fun _ : ι=>K) i)) with h|h
    · rw [h]
      exact Ideal.mem_bot.mpr (hv ⟨i,h⟩)
    · rw [h]
      exact Submodule.mem_top

def restrictCoordinates (S : Set ι) : (ι→K)→ₐ[K] (S→K) where
  toFun v i := v i.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem restrictCoordinates_surjective (S : Set ι) :
    Function.Surjective (restrictCoordinates (K:=K) S) := by
  intro v
  refine ⟨fun i=>if hi:i∈S then v ⟨i,hi⟩ else 0,?_⟩
  funext i
  change (if hi : (i:ι)∈S then v ⟨i.val,hi⟩ else 0)=v i
  simp [i.property]

theorem restrictCoordinates_ker [Finite ι] (I : Ideal (ι→K)) :
    RingHom.ker (restrictCoordinates (K:=K) (liveCoordinates I)).toRingHom=I := by
  ext v
  change restrictCoordinates (K:=K) (liveCoordinates I) v=0 ↔ v∈I
  rw [mem_ideal_iff_zero_live I v]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    exact funext h

/-- A quotient of a finite coordinate algebra by any ideal is again a
split coordinate algebra. -/
def quotientSplitEquiv [Finite ι] (I : Ideal (ι→K)) :
    ((ι→K) ⧸ I) ≃ₐ[K] (liveCoordinates I→K) := by
  let f := restrictCoordinates (K:=K) (liveCoordinates I)
  exact (Ideal.quotientEquivAlgOfEq K (restrictCoordinates_ker I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f:=f) (restrictCoordinates_surjective (liveCoordinates I)))

/-- A scalar-valued algebra homomorphism on a finite coordinate algebra
is exactly evaluation at one coordinate. -/
theorem algHom_is_coordinate [Fintype ι] (f : (ι→K)→ₐ[K] K) :
    ∃ i, ∀ v : ι→K, f v=v i := by
  have hsum : (∑ i : ι,Pi.single i 1 : ι→K)=1 := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [h.symm]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hex : ∃ i : ι,f (Pi.single i 1)≠0 := by
    by_contra hn
    push_neg at hn
    have h := congrArg f hsum
    rw [map_sum,map_one] at h
    simp [hn] at h
  obtain ⟨i,hi⟩:=hex
  have hmul : (Pi.single i 1 : ι→K)*Pi.single i 1=Pi.single i 1 := by
    funext j
    by_cases h : j=i <;> simp [h]
  have h := congrArg f hmul
  rw [map_mul] at h
  have hone : f (Pi.single i 1)=1 := by
    apply mul_left_cancel₀ hi
    simpa using h
  refine ⟨i,fun v=>?_⟩
  have hv : v*Pi.single i 1=algebraMap K (ι→K) (v i)*Pi.single i 1 := by
    funext j
    by_cases h : j=i <;> simp [h]
  have hh := congrArg f hv
  rw [map_mul,map_mul,f.commutes,hone,mul_one,mul_one] at hh
  exact hh

/-- An algebra equivalence of two finite coordinate algebras is induced
by a permutation of their coordinates. -/
theorem algEquiv_is_reindex {κ : Type*} [Fintype ι] [Fintype κ]
    (E : (ι→K)≃ₐ[K] (κ→K)) :
    ∃ e : κ≃ι, ∀ v : ι→K, E v=v∘e := by
  have h (j : κ) := algHom_is_coordinate ((Pi.evalAlgHom K (fun _ : κ=>K) j).comp E.toAlgHom)
  choose e he using h
  have hE (j : κ) (v : ι→K) : E v j=v (e j) := he j v
  have hinj : Function.Injective e := by
    intro i j hij
    obtain ⟨v,hv⟩:=E.surjective (Pi.single i 1)
    have hh : E v i=E v j := by rw [hE,hE,hij]
    rw [hv] at hh
    by_contra hn
    simpa [hn,Pi.single_apply] using hh
  have hsurj : Function.Surjective e := by
    intro i
    by_contra hn
    have hz : E (Pi.single i 1)=0 := by
      funext j
      rw [hE]
      have hh : e j≠i := fun h=>hn ⟨j,h⟩
      simp [hh]
    have h : (Pi.single i 1 : ι→K)=0 := E.injective (by rw [map_zero]; exact hz)
    have hh := congrFun h i
    simpa using hh
  refine ⟨Equiv.ofBijective e ⟨hinj,hsurj⟩,?_⟩
  intro v
  funext j
  exact hE j v

end
end RKResearch.Certified.SplitCoordinateAlgebra
