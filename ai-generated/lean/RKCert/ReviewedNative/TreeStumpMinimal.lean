module
public import RKCert.ReviewedNative.SplitCoordinateAlgebra
public import RKResearch.OrderConditions
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section
namespace RKResearch.Certified.TreeStumpMinimal

open RKResearch FiniteRootedTree SplitCoordinateAlgebra
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

/-- Linear span of all Butcher weight vectors. -/
def reachableSpan (A : Matrix ι ι K) : Submodule K (ι→K) :=
  Submodule.span K (Set.range (fun t : FiniteRootedTree=>Φ t A))

theorem weight_mem (A : Matrix ι ι K) (t : FiniteRootedTree) :
    Φ t A∈reachableSpan A := Submodule.subset_span ⟨t,rfl⟩

theorem reachable_mul_mem (A : Matrix ι ι K) (x y : ι→K)
    (hx : x∈reachableSpan A) (hy : y∈reachableSpan A) :
    x*y∈reachableSpan A := by
  apply Submodule.span_induction₂ (p:=fun u v _ _=>u*v∈reachableSpan A) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩
    rw [←Φ_rootedSum]
    exact weight_mem A (t#u)
  · intro y _
    simp
  · intro x _
    simp
  · intro x y z _ _ _ h₁ h₂
    rw [add_mul]
    exact (reachableSpan A).add_mem h₁ h₂
  · intro x y z _ _ _ h₁ h₂
    rw [mul_add]
    exact (reachableSpan A).add_mem h₁ h₂
  · intro r x y _ _ h
    rw [smul_mul_assoc]
    exact (reachableSpan A).smul_mem r h
  · intro r x y _ _ h
    rw [mul_smul_comm]
    exact (reachableSpan A).smul_mem r h

/-- The reachable Butcher weight algebra is a subalgebra of the stage
coordinate algebra, and is therefore split over every field. -/
def reachableAlgebra (A : Matrix ι ι K) : Subalgebra K (ι→K) :=
  (reachableSpan A).toSubalgebra (weight_mem A .leaf) (reachable_mul_mem A)

def weight (A : Matrix ι ι K) (t : FiniteRootedTree) : reachableAlgebra A :=
  ⟨Φ t A,weight_mem A t⟩

@[simp] theorem weight_val (A : Matrix ι ι K) (t : FiniteRootedTree) :
    (weight A t).val=Φ t A := rfl

theorem weights_span (A : Matrix ι ι K) :
    Submodule.span K (Set.range (weight A))=⊤ := by
  apply top_unique
  rintro ⟨v,h⟩ _
  change v∈reachableSpan A at h
  induction h using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t,rfl⟩:=hx
      exact Submodule.subset_span ⟨t,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy h₁ h₂ => exact Submodule.add_mem _ (h₁ trivial) (h₂ trivial)
  | smul r x hx h => exact Submodule.smul_mem _ r (h trivial)

theorem reachable_step_mem (A : Matrix ι ι K) {v : ι→K} (h : v∈reachableSpan A) :
    A*ᵥv∈reachableSpan A := by
  induction h using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t,rfl⟩:=hx
      simpa only [Φ,one_mul] using weight_mem A (.leaf ◂ t)
  | zero => simp
  | add x y hx hy h₁ h₂ =>
      rw [Matrix.mulVec_add]
      exact (reachableSpan A).add_mem h₁ h₂
  | smul r x hx h =>
      rw [Matrix.mulVec_smul]
      exact (reachableSpan A).smul_mem r h

/-- Extension restricted to the reachable algebra, viewed linearly. -/
def step (A : Matrix ι ι K) : reachableAlgebra A→ₗ[K] reachableAlgebra A where
  toFun v := ⟨A*ᵥv.val,reachable_step_mem A v.property⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add A x.val y.val)
  map_smul' c v := Subtype.ext (Matrix.mulVec_smul A c v.val)

def output (A : Matrix ι ι K) (b : ι→K) : reachableAlgebra A→ₗ[K] K where
  toFun v := b ⬝ᵥ v.val
  map_add' x y := dotProduct_add b x.val y.val
  map_smul' c v := dotProduct_smul c b v.val

@[simp] theorem step_weight (A : Matrix ι ι K) (t : FiniteRootedTree) :
    step A (weight A t)=weight A (.leaf ◂ t) := by
  apply Subtype.ext
  simp [step,Φ]

@[simp] theorem weight_mul (A : Matrix ι ι K) (t u : FiniteRootedTree) :
    weight A t*weight A u=weight A (t#u) := by
  apply Subtype.ext
  simp [Φ_rootedSum]

/-- A one-slot tree context. The constructors precompose a context by
extension or rooted sum with a fixed tree. -/
inductive Stump where
  | hole
  | extension (C : Stump)
  | rootedSum (C : Stump) (t : FiniteRootedTree)

def Stump.plug : Stump→FiniteRootedTree→FiniteRootedTree
  | .hole,t => t
  | .extension C,t => C.plug (.leaf ◂ t)
  | .rootedSum C u,t => C.plug (u#t)

def read (A : Matrix ι ι K) (b : ι→K) :
    Stump→(reachableAlgebra A→ₗ[K] K)
  | .hole => output A b
  | .extension C => (read A b C).comp (step A)
  | .rootedSum C t => (read A b C).comp (LinearMap.mulLeft K (weight A t))

theorem read_weight (A : Matrix ι ι K) (b : ι→K) (C : Stump) (t : FiniteRootedTree) :
    read A b C (weight A t)=b ⬝ᵥ Φ (C.plug t) A := by
  induction C generalizing t with
  | hole => rfl
  | extension C ih => simpa [read,Stump.plug] using ih (.leaf ◂ t)
  | rootedSum C u ih => simpa [read,Stump.plug,LinearMap.mulLeft_apply] using ih (u#t)

/-- The elements annihilated by every stump form an invariant ideal.
Only the multiplication by actual trees needs to be checked; the
linear span then gives the full ideal property. -/
def unobservable (A : Matrix ι ι K) (b : ι→K) : Ideal (reachableAlgebra A) where
  carrier := {u | ∀ C, read A b C u=0}
  zero_mem' := by intro C; exact map_zero _
  add_mem' := by
    intro u v hu hv C
    rw [map_add,hu C,hv C,add_zero]
  smul_mem' := by
    intro r v hv C
    change read A b C (r*v)=0
    let ell := (read A b C).comp (LinearMap.mulLeft K v)
    have hker : Submodule.span K (Set.range (weight A))≤ell.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨t,rfl⟩
      change read A b C (v*weight A t)=0
      rw [mul_comm]
      exact hv (.rootedSum C t)
    have hr : r∈Submodule.span K (Set.range (weight A)) := by rw [weights_span]; trivial
    have hh := hker hr
    change read A b C (v*r)=0 at hh
    simpa only [mul_comm] using hh

theorem mem_unobservable {A : Matrix ι ι K} {b : ι→K} {u : reachableAlgebra A} :
    u∈unobservable A b ↔ ∀ C, read A b C u=0 := Iff.rfl

theorem unobservable_step {A : Matrix ι ι K} {b : ι→K} {u : reachableAlgebra A}
    (h : u∈unobservable A b) : step A u∈unobservable A b := by
  intro C
  exact h (.extension C)

theorem unobservable_output {A : Matrix ι ι K} {b : ι→K} {u : reachableAlgebra A}
    (h : u∈unobservable A b) : output A b u=0 := h .hole

/-- The observable coordinate factors of the reachable algebra. -/
def minimalStages (A : Matrix ι ι K) (b : ι→K) :=
  liveCoordinates ((unobservable A b).map (splitEquiv (reachableAlgebra A)).toRingHom)

/-- Coordinate realization of the quotient by the unobservable ideal. -/
def reductionMap (A : Matrix ι ι K) (b : ι→K) :
    reachableAlgebra A→ₐ[K] (minimalStages A b→K) :=
  (restrictCoordinates _).comp (splitEquiv (reachableAlgebra A)).toAlgHom

theorem reductionMap_surjective (A : Matrix ι ι K) (b : ι→K) :
    Function.Surjective (reductionMap A b) :=
  (restrictCoordinates_surjective _).comp (splitEquiv _).surjective

theorem reductionMap_zero_iff (A : Matrix ι ι K) (b : ι→K) (u : reachableAlgebra A) :
    reductionMap A b u=0 ↔ u∈unobservable A b := by
  let e := splitEquiv (reachableAlgebra A)
  let I := (unobservable A b).map e.toRingHom
  have h : restrictCoordinates (liveCoordinates I) (e u)=0 ↔ e u∈I := by
    change e u∈RingHom.ker (restrictCoordinates (K:=K) (liveCoordinates I)).toRingHom ↔ _
    rw [restrictCoordinates_ker]
  change restrictCoordinates (liveCoordinates I) (e u)=0 ↔ _
  rw [h]
  change e u∈(unobservable A b).map e.toRingHom ↔ _
  rw [Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective]
  constructor
  · rintro ⟨v,hv,he⟩
    exact (e.injective he) ▸ hv
  · intro h'
    exact ⟨u,h',rfl⟩

instance (A : Matrix ι ι K) (b : ι→K) : Finite (minimalStages A b) := by
  unfold minimalStages
  infer_instance

/-- An explicit linear section: extend a reduced coordinate function by
zero to the discarded blocks, then lift through the split algebra. -/
def extendByZero {J : Type*} (S : Set J) : (S→K)→ₗ[K] (J→K) where
  toFun v j := if hj:j∈S then v ⟨j,hj⟩ else 0
  map_add' x y := by
    funext j
    change (if hj:j∈S then (x+y) ⟨j,hj⟩ else 0)=_
    by_cases h:j∈S <;> simp [h]
  map_smul' c v := by
    funext j
    change (if hj:j∈S then (c • v) ⟨j,hj⟩ else 0)=_
    by_cases h:j∈S <;> simp [h]

def reductionSection (A : Matrix ι ι K) (b : ι→K) :
    (minimalStages A b→K)→ₗ[K] reachableAlgebra A :=
  (splitEquiv (reachableAlgebra A)).symm.toLinearMap.comp (extendByZero _)

theorem reductionMap_section (A : Matrix ι ι K) (b : ι→K)
    (v : minimalStages A b→K) :
    reductionMap A b (reductionSection A b v)=v := by
  funext j
  let e := splitEquiv (reachableAlgebra A)
  change e (e.symm (extendByZero _ v)) j.val=v j
  rw [e.apply_symm_apply]
  change (if hj : j.val∈minimalStages A b then v ⟨j.val,hj⟩ else 0)=v j
  simp [j.property]

theorem reduction_discrepancy (A : Matrix ι ι K) (b : ι→K) (u : reachableAlgebra A) :
    reductionSection A b (reductionMap A b u)-u∈unobservable A b := by
  apply (reductionMap_zero_iff A b _).mp
  rw [map_sub,reductionMap_section,sub_self]

def reducedStep (A : Matrix ι ι K) (b : ι→K) :
    (minimalStages A b→K)→ₗ[K] (minimalStages A b→K) :=
  (reductionMap A b).toLinearMap.comp ((step A).comp (reductionSection A b))

def reducedOutput (A : Matrix ι ι K) (b : ι→K) :
    (minimalStages A b→K)→ₗ[K] K :=
  (output A b).comp (reductionSection A b)

theorem reducedStep_intertwine (A : Matrix ι ι K) (b : ι→K) (u : reachableAlgebra A) :
    reducedStep A b (reductionMap A b u)=reductionMap A b (step A u) := by
  have h := (reductionMap_zero_iff A b _).mpr (unobservable_step (reduction_discrepancy A b u))
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact h

theorem reducedOutput_intertwine (A : Matrix ι ι K) (b : ι→K) (u : reachableAlgebra A) :
    reducedOutput A b (reductionMap A b u)=output A b u := by
  have h := unobservable_output (reduction_discrepancy A b u)
  rw [map_sub,sub_eq_zero] at h
  exact h

def reducedMatrix (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)] :
    Matrix (minimalStages A b) (minimalStages A b) K :=
  LinearMap.toMatrix' (reducedStep A b)

def reducedWeights (A : Matrix ι ι K) (b : ι→K) : minimalStages A b→K :=
  fun i=>reducedOutput A b (Pi.single i 1)

theorem reducedMatrix_mulVec (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)]
    (v : minimalStages A b→K) : reducedMatrix A b*ᵥv=reducedStep A b v := by
  change Matrix.toLin' (LinearMap.toMatrix' (reducedStep A b)) v=reducedStep A b v
  rw [Matrix.toLin'_toMatrix']

theorem reducedWeights_dotProduct (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)]
    (v : minimalStages A b→K) : reducedWeights A b ⬝ᵥv=reducedOutput A b v := by
  have hv : (∑ i, v i • (Pi.single i 1 : minimalStages A b→K))=v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  conv_rhs => rw [←hv,map_sum]
  simp [dotProduct,reducedWeights,mul_comm,map_smul]

theorem reducedTableau_weight (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)]
    (t : FiniteRootedTree) : Φ t (reducedMatrix A b)=reductionMap A b (weight A t) := by
  induction t with
  | leaf => exact (map_one (reductionMap A b)).symm
  | butcherProduct t u ht hu =>
      rw [Φ,ht,hu,reducedMatrix_mulVec,reducedStep_intertwine,←map_mul,step_weight,weight_mul]
      simp [rootedSum]

theorem reducedTableau_elementary (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)]
    (t : FiniteRootedTree) : reducedWeights A b ⬝ᵥΦ t (reducedMatrix A b)=b ⬝ᵥΦ t A := by
  rw [reducedTableau_weight,reducedWeights_dotProduct,reducedOutput_intertwine]
  rfl

/-- The complete elementary-weight series is realized by the split,
observable factors of its reachable algebra. -/
theorem exists_reduced_tableau (A : Matrix ι ι K) (b : ι→K)
    [Fintype (minimalStages A b)] :
    ∃ A' : Matrix (minimalStages A b) (minimalStages A b) K, ∃ b',
      (∀ t, Φ t A'=reductionMap A b (weight A t)) ∧
      ∀ t, b' ⬝ᵥ Φ t A'=b ⬝ᵥ Φ t A :=
  ⟨reducedMatrix A b,reducedWeights A b,reducedTableau_weight A b,reducedTableau_elementary A b⟩

/-- Evaluation extends linearly to arbitrary finite formal combinations of
rooted trees. -/
def formalEval (A : Matrix ι ι K) :
    (FiniteRootedTree→₀K)→ₗ[K] reachableAlgebra A :=
  Finsupp.linearCombination K (weight A)

theorem formalEval_surjective (A : Matrix ι ι K) :
    Function.Surjective (formalEval A) := by
  rw [←LinearMap.range_eq_top,formalEval,Finsupp.range_linearCombination,weights_span]

/-- The elementary series determines every tree–stump pairing on the
formal tree vector space. -/
theorem formal_read_eq {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') (C : Stump) :
    (read A b C).comp (formalEval A)=(read A' b' C).comp (formalEval A') := by
  apply Finsupp.lhom_ext
  intro t c
  simp only [LinearMap.comp_apply,formalEval,Finsupp.linearCombination_single,map_smul,read_weight]
  rw [h]

/-- Reduction is universal among all realizations of the same complete
series: their reachable algebras surject linearly onto the observable
coordinate algebra. -/
theorem exists_comparison {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') :
    ∃ f : reachableAlgebra A'→ₗ[K] (minimalStages A b→K), Function.Surjective f ∧
      ∀ t,f (weight A' t)=reductionMap A b (weight A t) := by
  let e := formalEval A'
  let g := (reductionMap A b).toLinearMap.comp (formalEval A)
  have he : Function.Surjective e := formalEval_surjective A'
  have hg : Function.Surjective g := (reductionMap_surjective A b).comp (formalEval_surjective A)
  have hker : e.ker≤g.ker := by
    intro v hv
    change formalEval A' v=0 at hv
    change reductionMap A b (formalEval A v)=0
    apply (reductionMap_zero_iff A b _).mpr
    intro C
    have hh := congrArg (fun l : (FiniteRootedTree→₀K)→ₗ[K] K=>l v) (formal_read_eq A b A' b' h C)
    change read A b C (formalEval A v)=read A' b' C (formalEval A' v) at hh
    rwa [hv,map_zero] at hh
  let u := e.ker.liftQ g hker
  let E := e.quotKerEquivOfSurjective he
  let f := u.comp E.symm.toLinearMap
  have hcomp (v : FiniteRootedTree→₀K) : f (e v)=g v := by
    change u (E.symm (e v))=g v
    rw [show E.symm (e v)=e.ker.mkQ v from e.quotKerEquivOfSurjective_symm_apply he v]
    rfl
  refine ⟨f,?_,?_⟩
  · intro y
    obtain ⟨v,hv⟩:=hg y
    exact ⟨e v,(hcomp v).trans hv⟩
  · intro t
    have ht := hcomp (Finsupp.single t 1)
    simpa [e,g,formalEval] using ht

/-- The reduced tableau has the least possible number of stages among
all tableaux realizing the complete elementary-weight series. -/
theorem minimalStages_le {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)]
    (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') :
    Fintype.card (minimalStages A b)≤Fintype.card κ := by
  obtain ⟨f,hf,_⟩:=exists_comparison A b A' b' h
  have hdim := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_pi_fintype] at hdim
  have hU := Submodule.finrank_le (reachableAlgebra A').toSubmodule
  rw [Module.finrank_pi_fintype] at hU
  simpa using hdim.trans hU

theorem reductionMap_apply_rep (A : Matrix ι ι K) (b : ι→K)
    (u : reachableAlgebra A) (j : minimalStages A b) (i : ι)
    (hi : blockOf (reachableAlgebra A) i=j.val) :
    reductionMap A b u j=u.val i := by
  change blockEval (reachableAlgebra A) u j.val=_
  rw [←hi,blockEval_blockOf]

theorem reductionSection_val (A : Matrix ι ι K) (b : ι→K)
    (v : minimalStages A b→K) (i : ι) :
    (reductionSection A b v).val i =
      if h : blockOf (reachableAlgebra A) i∈minimalStages A b then v ⟨_,h⟩ else 0 := by
  let e := splitEquiv (reachableAlgebra A)
  have h := congrArg (fun f : Blocks (reachableAlgebra A)→K=>f (blockOf (reachableAlgebra A) i))
    (e.apply_symm_apply (extendByZero (minimalStages A b) v))
  change blockEval (reachableAlgebra A) (reductionSection A b v) (blockOf (reachableAlgebra A) i)=_ at h
  rw [blockEval_blockOf] at h
  exact h

theorem reductionSection_single (A : Matrix ι ι K) (b : ι→K)
    (j : minimalStages A b) (i : ι) :
    (reductionSection A b (Pi.single j 1)).val i =
      if blockOf (reachableAlgebra A) i=j.val then 1 else 0 := by
  rw [reductionSection_val]
  by_cases h : blockOf (reachableAlgebra A) i∈minimalStages A b
  · rw [dite_eq_left h]
    simp only [Pi.single_apply]
    congr 1
    rw [Subtype.ext_iff]
  · have hn : blockOf (reachableAlgebra A) i≠j.val := by
      intro he
      apply h
      rw [he]
      exact j.property
    rw [dite_eq_right h,ite_eq_right hn]

/-- Entry of the reduced matrix: add all original coefficients in the
source block of the chosen target representative. -/
theorem reducedMatrix_entry (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)]
    (i j : minimalStages A b) (r : ι) (hr : blockOf (reachableAlgebra A) r=i.val) :
    reducedMatrix A b i j=
      ∑ k∈Finset.univ.filter (fun k=>blockOf (reachableAlgebra A) k=j.val), A r k := by
  rw [reducedMatrix,LinearMap.toMatrix'_apply]
  change reductionMap A b (step A (reductionSection A b (Pi.single j 1))) i=_
  rw [reductionMap_apply_rep A b _ i r hr]
  change (A*ᵥ(reductionSection A b (Pi.single j 1)).val) r=_
  simp only [Matrix.mulVec,dotProduct,reductionSection_single,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_filter]

/-- The physical coordinates belonging to a block of reachable values. -/
def blockMembers {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (q : Blocks (reachableAlgebra A)) : Finset (Fin s) :=
  Finset.univ.filter (fun i=>blockOf (reachableAlgebra A) i=q)

theorem blockMembers_nonempty {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (q : Blocks (reachableAlgebra A)) : (blockMembers A q).Nonempty := by
  refine ⟨q.out,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  exact Quotient.out_eq q

def firstRepresentative {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (q : Blocks (reachableAlgebra A)) : Fin s :=
  (blockMembers A q).min' (blockMembers_nonempty A q)

theorem firstRepresentative_block {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (q : Blocks (reachableAlgebra A)) :
    blockOf (reachableAlgebra A) (firstRepresentative A q)=q := by
  have h : firstRepresentative A q∈blockMembers A q := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2

theorem firstRepresentative_le {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (q : Blocks (reachableAlgebra A)) (i : Fin s)
    (hi : blockOf (reachableAlgebra A) i=q) :
    firstRepresentative A q ≤ i := by
  have h : i∈blockMembers A q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  exact Finset.min'_le _ _ h

theorem firstRepresentative_injective {s : ℕ} (A : Matrix (Fin s) (Fin s) K) :
    Function.Injective (firstRepresentative A) := by
  intro p q h
  rw [←firstRepresentative_block A p,←firstRepresentative_block A q,h]

theorem reducedMatrix_lower {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    [Fintype (minimalStages A b)] (hA : ∀ i j,i<j → A i j=0)
    (i j : minimalStages A b)
    (hij : firstRepresentative A i.val<firstRepresentative A j.val) :
    reducedMatrix A b i j=0 := by
  rw [reducedMatrix_entry A b i j _ (firstRepresentative_block A i.val)]
  apply Finset.sum_eq_zero
  intro k hk
  exact hA _ _ (hij.trans_le (firstRepresentative_le A j.val k (Finset.mem_filter.mp hk).2))

theorem reducedMatrix_diagonal {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    [Fintype (minimalStages A b)] (hA : ∀ i j,i<j → A i j=0)
    (i : minimalStages A b) :
    reducedMatrix A b i i=A (firstRepresentative A i.val) (firstRepresentative A i.val) := by
  rw [reducedMatrix_entry A b i i _ (firstRepresentative_block A i.val)]
  apply Finset.sum_eq_single (firstRepresentative A i.val)
  · intro k hk hne
    have hle := firstRepresentative_le A i.val k (Finset.mem_filter.mp hk).2
    exact hA _ _ (lt_of_le_of_ne hle hne.symm)
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,firstRepresentative_block A i.val⟩)).elim

/-- Reindexing a tableau preserves every elementary weight. -/
theorem elementary_reindex {κ : Type*} [Fintype κ] (e : κ≃ι)
    (A : Matrix ι ι K) (b : ι→K) (t : FiniteRootedTree) :
    (b∘e) ⬝ᵥΦ t (A.submatrix e e)=b ⬝ᵥΦ t A := by
  have h (t : FiniteRootedTree) : Φ t (A.submatrix e e)=Φ t A∘e := by
    induction t with
    | leaf => rfl
    | butcherProduct u v hu hv =>
      rw [Φ,hu,hv,Matrix.submatrix_mulVec_equiv]
      have he : (Φ v A∘e)∘e.symm=Φ v A := by funext i; simp
      rw [he]
      rfl
  rw [h,dotProduct,dotProduct]
  exact Fintype.sum_equiv e _ _ (fun _=>rfl)

/-- The minimal tableau can be ordered chronologically by the earliest
physical representative of each retained block. Lower triangularity
survives and each reduced diagonal entry equals its representative's
diagonal entry. Thus ERK, DIRK and strict SDIRK preserve their classes
under the canonical minimum-stage reduction. -/
theorem exists_ordered_reduced_tableau {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    [Fintype (minimalStages A b)] (hA : ∀ i j,i<j → A i j=0) :
    ∃ r : Fin (Fintype.card (minimalStages A b))→Fin s, StrictMono r ∧
      ∃ A' : Matrix (Fin (Fintype.card (minimalStages A b)))
        (Fin (Fintype.card (minimalStages A b))) K, ∃ b',
        (∀ i j,i<j → A' i j=0) ∧
        (∀ i,A' i i=A (r i) (r i)) ∧
        (∀ t,b' ⬝ᵥΦ t A'=b ⬝ᵥΦ t A) := by
  let f : minimalStages A b→Fin s := fun i=>firstRepresentative A i.val
  have hf : Function.Injective f := fun i j h=>Subtype.ext ((firstRepresentative_injective A) h)
  let _ : LinearOrder (minimalStages A b) := LinearOrder.lift' f hf
  let e := Fintype.orderIsoFinOfCardEq (minimalStages A b) rfl
  refine ⟨f∘e,?_,(reducedMatrix A b).submatrix e e,reducedWeights A b∘e,?_,?_,?_⟩
  · intro i j hij
    exact e.strictMono hij
  · intro i j hij
    exact reducedMatrix_lower A b hA (e i) (e j) (e.strictMono hij)
  · intro i
    exact reducedMatrix_diagonal A b hA (e i)
  · intro t
    exact (elementary_reindex e.toEquiv (reducedMatrix A b) (reducedWeights A b) t).trans
      (reducedTableau_elementary A b t)

/-- One column of the tree–stump matrix, indexed by all one-slot contexts. -/
def pairingColumn (A : Matrix ι ι K) (b : ι→K) (t : FiniteRootedTree) : Stump→K :=
  fun C=>b ⬝ᵥΦ (C.plug t) A

def allReads (A : Matrix ι ι K) (b : ι→K) :
    reachableAlgebra A→ₗ[K] (Stump→K) :=
  LinearMap.pi (read A b)

theorem allReads_ker_eq (A : Matrix ι ι K) (b : ι→K) :
    (allReads A b).ker=(reductionMap A b).toLinearMap.ker := by
  ext u
  change allReads A b u=0 ↔ reductionMap A b u=0
  rw [reductionMap_zero_iff]
  constructor
  · intro h C
    exact congrFun h C
  · intro h
    exact funext h

theorem pairing_span_eq_range (A : Matrix ι ι K) (b : ι→K) :
    Submodule.span K (Set.range (pairingColumn A b))=(allReads A b).range := by
  have h : pairingColumn A b=(allReads A b)∘weight A := by
    funext t C
    exact (read_weight A b C t).symm
  rw [h,Set.range_comp,←Submodule.map_span,weights_span,LinearMap.range_eq_map]

/-- The rank of the complete tree–stump matrix, defined as the dimension
of the span of its columns, equals the minimum number of stages of an
ordinary tableau realizing the series. -/
theorem pairing_rank_eq_minimalStages (A : Matrix ι ι K) (b : ι→K)
    [Fintype (minimalStages A b)] :
    Module.finrank K (Submodule.span K (Set.range (pairingColumn A b)))=
      Fintype.card (minimalStages A b) := by
  rw [pairing_span_eq_range]
  have h := LinearMap.finrank_range_add_finrank_ker (allReads A b)
  have g := LinearMap.finrank_range_add_finrank_ker (reductionMap A b).toLinearMap
  rw [allReads_ker_eq] at h
  rw [LinearMap.range_eq_top.mpr (reductionMap_surjective A b),finrank_top,
    Module.finrank_pi_fintype] at g
  simp only [Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at g
  change Fintype.card (minimalStages A b)+Module.finrank K ↥((reductionMap A b).toLinearMap.ker)=Module.finrank K (reachableAlgebra A) at g
  omega

def reducedFormalEval (A : Matrix ι ι K) (b : ι→K) :
    (FiniteRootedTree→₀K)→ₗ[K] (minimalStages A b→K) :=
  (reductionMap A b).toLinearMap.comp (formalEval A)

theorem reducedFormalEval_surjective (A : Matrix ι ι K) (b : ι→K) :
    Function.Surjective (reducedFormalEval A b) :=
  (reductionMap_surjective A b).comp (formalEval_surjective A)

theorem reducedFormalEval_single (A : Matrix ι ι K) (b : ι→K)
    (t : FiniteRootedTree) (c : K) :
    reducedFormalEval A b (Finsupp.single t c)=c • reductionMap A b (weight A t) := by
  simp [reducedFormalEval,formalEval]

theorem reducedFormalEval_ker_eq {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') :
    (reducedFormalEval A b).ker=(reducedFormalEval A' b').ker := by
  ext v
  change reductionMap A b (formalEval A v)=0 ↔ reductionMap A' b' (formalEval A' v)=0
  rw [reductionMap_zero_iff,reductionMap_zero_iff,mem_unobservable,mem_unobservable]
  apply forall_congr'
  intro C
  have hh := congrArg (fun l : (FiniteRootedTree→₀K)→ₗ[K] K=>l v) (formal_read_eq A b A' b' h C)
  change read A b C (formalEval A v)=read A' b' C (formalEval A' v) at hh
  rw [hh]

/-- An elementary-weight series determines the minimal coordinate algebra
up to a unique linear equivalence sending each tree label to itself. -/
def canonicalLinearEquiv {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') :
    (minimalStages A b→K) ≃ₗ[K] (minimalStages A' b'→K) :=
  ((reducedFormalEval A b).quotKerEquivOfSurjective (reducedFormalEval_surjective A b)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (reducedFormalEval_ker_eq A b A' b' h)).trans
      ((reducedFormalEval A' b').quotKerEquivOfSurjective (reducedFormalEval_surjective A' b')))

theorem canonicalLinearEquiv_formal {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') (v : FiniteRootedTree→₀K) :
    canonicalLinearEquiv A b A' b' h (reducedFormalEval A b v)=reducedFormalEval A' b' v := by
  unfold canonicalLinearEquiv
  simp only [LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem canonicalLinearEquiv_weight {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') (t : FiniteRootedTree) :
    canonicalLinearEquiv A b A' b' h (reductionMap A b (weight A t))=
      reductionMap A' b' (weight A' t) := by
  simpa only [reducedFormalEval_single,one_smul] using
    canonicalLinearEquiv_formal A b A' b' h (Finsupp.single t 1)

theorem reducedWeights_span (A : Matrix ι ι K) (b : ι→K) :
    Submodule.span K (Set.range (fun t=>reductionMap A b (weight A t)))=⊤ := by
  have h : (fun t=>reductionMap A b (weight A t))=(reductionMap A b).toLinearMap∘weight A := rfl
  rw [h,Set.range_comp,←Submodule.map_span,weights_span,←LinearMap.range_eq_map,
    LinearMap.range_eq_top.mpr (reductionMap_surjective A b)]

/-- The canonical equivalence is multiplicative: only tree products need
to be checked, and their linear span is the whole reduced algebra. -/
theorem canonicalLinearEquiv_mul {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') (x y : minimalStages A b→K) :
    canonicalLinearEquiv A b A' b' h (x*y)=
      canonicalLinearEquiv A b A' b' h x*canonicalLinearEquiv A b A' b' h y := by
  let E := canonicalLinearEquiv A b A' b' h
  have hx : x∈Submodule.span K (Set.range (fun t=>reductionMap A b (weight A t))) := by
    rw [reducedWeights_span]; trivial
  have hy : y∈Submodule.span K (Set.range (fun t=>reductionMap A b (weight A t))) := by
    rw [reducedWeights_span]; trivial
  apply Submodule.span_induction₂ (p:=fun x y _ _=>E (x*y)=E x*E y) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩
    rw [←map_mul,weight_mul]
    change canonicalLinearEquiv A b A' b' h (reductionMap A b (weight A (t#u)))=_
    rw [canonicalLinearEquiv_weight]
    change _=_*_
    rw [show E (reductionMap A b (weight A t))=reductionMap A' b' (weight A' t) from canonicalLinearEquiv_weight A b A' b' h t,
      show E (reductionMap A b (weight A u))=reductionMap A' b' (weight A' u) from canonicalLinearEquiv_weight A b A' b' h u,
      ← map_mul,weight_mul]
  · intro _ _; simp
  · intro _ _; simp
  · intro x y z _ _ _ h₁ h₂
    simp only [add_mul,map_add,h₁,h₂]
  · intro x y z _ _ _ h₁ h₂
    simp only [mul_add,map_add,h₁,h₂]
  · intro r x y _ _ h
    rw [smul_mul_assoc,map_smul,h,map_smul,smul_mul_assoc]
  · intro r x y _ _ h
    rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]

def canonicalAlgEquiv {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') :
    (minimalStages A b→K) ≃ₐ[K] (minimalStages A' b'→K) := by
  let E := canonicalLinearEquiv A b A' b' h
  have hone : E 1=1 := by
    have hh := canonicalLinearEquiv_weight A b A' b' h .leaf
    change E (reductionMap A b 1)=reductionMap A' b' 1 at hh
    simpa only [map_one] using hh
  let f : (minimalStages A b→K)→ₐ[K] (minimalStages A' b'→K) := {
    toFun := E
    map_zero' := E.map_zero
    map_one' := hone
    map_add' := E.map_add
    map_mul' := canonicalLinearEquiv_mul A b A' b' h
    commutes' := fun c=>by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,hone] }
  exact AlgEquiv.ofBijective f E.bijective

theorem canonicalAlgEquiv_weight {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') (t : FiniteRootedTree) :
    canonicalAlgEquiv A b A' b' h (reductionMap A b (weight A t))=
      reductionMap A' b' (weight A' t) :=
  canonicalLinearEquiv_weight A b A' b' h t


theorem canonicalAlgEquiv_step {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') (v : minimalStages A b→K) :
    canonicalAlgEquiv A b A' b' h (reducedStep A b v)=
      reducedStep A' b' (canonicalAlgEquiv A b A' b' h v) := by
  let e := canonicalAlgEquiv A b A' b' h
  have he : e.toLinearMap.comp (reducedStep A b)=(reducedStep A' b').comp e.toLinearMap := by
    apply LinearMap.ext_on_range (reducedWeights_span A b)
    intro t
    change e (reducedStep A b (reductionMap A b (weight A t)))=
      reducedStep A' b' (e (reductionMap A b (weight A t)))
    rw [reducedStep_intertwine,step_weight]
    change canonicalAlgEquiv A b A' b' h (reductionMap A b (weight A (.leaf ◂ t)))=
      reducedStep A' b' (canonicalAlgEquiv A b A' b' h (reductionMap A b (weight A t)))
    rw [canonicalAlgEquiv_weight,canonicalAlgEquiv_weight,reducedStep_intertwine,step_weight]
  exact congrArg (fun g : (minimalStages A b→K)→ₗ[K] (minimalStages A' b'→K)=>g v) he

theorem canonicalAlgEquiv_output {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) (A' : Matrix κ κ K) (b' : κ→K)
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') (v : minimalStages A b→K) :
    reducedOutput A b v=reducedOutput A' b' (canonicalAlgEquiv A b A' b' h v) := by
  let e := canonicalAlgEquiv A b A' b' h
  have he : reducedOutput A b=(reducedOutput A' b').comp e.toLinearMap := by
    apply LinearMap.ext_on_range (reducedWeights_span A b)
    intro t
    change reducedOutput A b (reductionMap A b (weight A t))=
      reducedOutput A' b' (canonicalAlgEquiv A b A' b' h (reductionMap A b (weight A t)))
    rw [canonicalAlgEquiv_weight,reducedOutput_intertwine,reducedOutput_intertwine]
    exact h t
  exact congrArg (fun g : (minimalStages A b→K)→ₗ[K] K=>g v) he


/-- Two realizations of the same complete elementary-weight series have
the same canonical reduced tableau up to a stage permutation. -/
theorem reducedTableaux_reindex {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (b : ι→K) [Fintype (minimalStages A b)]
    (A' : Matrix κ κ K) (b' : κ→K) [Fintype (minimalStages A' b')]
    (h : ∀ t,b ⬝ᵥΦ t A=b' ⬝ᵥΦ t A') :
    ∃ e : minimalStages A' b'≃minimalStages A b,
      reducedMatrix A' b'=(reducedMatrix A b).submatrix e e ∧
      reducedWeights A' b'=reducedWeights A b∘e := by
  let E := canonicalAlgEquiv A b A' b' h
  obtain ⟨e,he⟩:=algEquiv_is_reindex E
  have hsingle (j : minimalStages A' b') :
      E (Pi.single (e j) 1)=Pi.single j 1 := by
    rw [he]
    funext i
    simp [Function.comp_def,Pi.single_apply,e.injective.eq_iff]
  refine ⟨e,?_,?_⟩
  · ext i j
    have hh := canonicalAlgEquiv_step A b A' b' h (Pi.single (e j) 1)
    change E (reducedStep A b (Pi.single (e j) 1))=
      reducedStep A' b' (E (Pi.single (e j) 1)) at hh
    rw [hsingle,he] at hh
    simpa [reducedMatrix,LinearMap.toMatrix'_apply,Matrix.submatrix_apply] using (congrFun hh i).symm
  · funext j
    have hh := canonicalAlgEquiv_output A b A' b' h (Pi.single (e j) 1)
    change reducedOutput A b (Pi.single (e j) 1)=reducedOutput A' b' (E (Pi.single (e j) 1)) at hh
    rw [hsingle] at hh
    exact hh.symm

end
end RKResearch.Certified.TreeStumpMinimal
