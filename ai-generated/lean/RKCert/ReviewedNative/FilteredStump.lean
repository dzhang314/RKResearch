module
public import RKCert.ReviewedNative.FilteredShift
public import RKCert.ReviewedNative.PrescribedTreeStump

@[expose] public section
namespace RKResearch.Certified.FilteredStump
open RKResearch FiniteRootedTree DiagonalTreeShift FilteredShift TreeStumpMinimal PrescribedTreeStump
open scoped FiniteRootedTree Matrix Classical
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Substituting a linear combination into a stump preserves its linearity
and increases its grade by precisely the stump cost bound. -/
def substitute (C : Stump) : TreeCombination K →ₗ[K] TreeCombination K :=
  lift K (fun t => atom K (C.plug t))

@[simp] theorem substitute_atom (C : Stump) (t : FiniteRootedTree) :
    substitute (K:=K) C (atom K t)=atom K (C.plug t) := lift_atom K _ t

theorem substitute_mem (C : Stump) {n : ℕ} {x : TreeCombination K}
    (hx : x∈low K n) : substitute C x∈low K (n+stumpCost C) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,rfl⟩:=hx
    rw [substitute_atom]
    apply atom_mem
    rw [order_plug]
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The linear functional represented by a stump in any commutative
algebra model, whether or not it is a stage coordinate algebra. -/
def algebraRead (D : B→ₗ[K] B) (out : B→ₗ[K] K) : Stump→(B→ₗ[K] K)
  | .hole => out
  | .extension C => (algebraRead D out C).comp D
  | .rootedSum C t => (algebraRead D out C).comp (LinearMap.mulLeft K (algebraWeight D t))

theorem algebraRead_weight (D : B→ₗ[K] B) (out : B→ₗ[K] K) (C : Stump)
    (t : FiniteRootedTree) :
    algebraRead D out C (algebraWeight D t)=out (algebraWeight D (C.plug t)) := by
  induction C generalizing t with
  | hole => rfl
  | extension C ih =>
    simp only [algebraRead,LinearMap.comp_apply,Stump.plug]
    simpa [algebraWeight] using ih (.leaf ◂ t)
  | rootedSum C u ih =>
    simp only [algebraRead,LinearMap.comp_apply,LinearMap.mulLeft_apply,Stump.plug]
    simpa [algebraWeight_rootedSum] using ih (u#t)

theorem algebraRead_lift (D : B→ₗ[K] B) (out : B→ₗ[K] K) (C : Stump)
    (x : TreeCombination K) :
    algebraRead D out C (algebraLift D x)=
      lift K (fun t=>out (algebraWeight D t)) (substitute C x) := by
  change ((algebraRead D out C).comp (algebraLift D)) x=
    ((lift K (fun t=>out (algebraWeight D t))).comp (substitute C)) x
  apply LinearMap.congr_fun
  apply hom_ext_atoms K
  intro t
  simp [algebraRead_weight]

variable {P : Type*} [CommRing P] [Algebra K P]

/-- A bounded-grade pairing is determined by the known finite prefix
of the elementary series. -/
theorem pairing_eq_of_prefix (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (E : P→ₗ[K] P) (q : P→ₗ[K] K) (p : ℕ)
    (h : ∀ t,t.order.val≤p → out (algebraWeight D t)=q (algebraWeight E t))
    (C : Stump) {n : ℕ} {x : TreeCombination K} (hx : x∈low K n)
    (hn : n+stumpCost C+1≤p) :
    algebraRead D out C (algebraLift D x)=algebraRead E q C (algebraLift E x) := by
  rw [algebraRead_lift,algebraRead_lift]
  apply lift_eq_on_low K _ _ (n+stumpCost C)
  · intro t ht
    exact h t (ht.trans hn)
  · exact substitute_mem C hx

/-- Any linear combination annihilated by one model is invisible to all
bounded-cost stump functionals in every model matching the prefix. -/
theorem annihilator_of_prefix (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (E : P→ₗ[K] P) (q : P→ₗ[K] K) (p : ℕ)
    (h : ∀ t,t.order.val≤p → out (algebraWeight D t)=q (algebraWeight E t))
    (C : Stump) {n : ℕ} {x : TreeCombination K} (hx : x∈low K n)
    (hn : n+stumpCost C+1≤p) (hz : algebraLift E x=0) :
    algebraRead D out C (algebraLift D x)=0 := by
  rw [pairing_eq_of_prefix D out E q p h C hx hn,hz,map_zero]


/-- The product of (x-a) over a list of scalars, formed in the rooted-sum
algebra of formal tree combinations. -/
def rootProduct (x : TreeCombination K) : List K → TreeCombination K
  | [] => atom K .leaf
  | a::as => join K (x-a • atom K .leaf) (rootProduct x as)

theorem rootProduct_mem {G : ℕ} {x : TreeCombination K} (hx : x∈low K G)
    (as : List K) : rootProduct x as∈low K (G*as.length) := by
  induction as with
  | nil => exact atom_mem K .leaf (by simp [order])
  | cons a as ih =>
    rw [rootProduct,List.length_cons,Nat.mul_succ]
    have h1 : atom K .leaf∈low K G := atom_mem K .leaf (by simp [order])
    have h2 := Submodule.sub_mem _ hx (Submodule.smul_mem _ a h1)
    simpa only [Nat.add_comm] using join_mem K h2 ih

theorem algebraLift_rootProduct (D : B→ₗ[K] B) (x : TreeCombination K)
    (as : List K) :
    algebraLift D (rootProduct x as)=
      (as.map (fun a=>algebraLift D x-algebraMap K B a)).prod := by
  induction as with
  | nil => simp [rootProduct,algebraWeight]
  | cons a as ih =>
    simp [rootProduct,algebraLift_join,ih,Algebra.smul_def,sub_mul]

/-- In a finite coordinate model, the product vanishes when the list
contains every coordinate of the chosen weight combination. -/
theorem coordinate_rootProduct_zero {ι : Type*} [Fintype ι]
    (E : (ι→K)→ₗ[K] (ι→K)) (x : TreeCombination K) (as : List K)
    (h : ∀ i,algebraLift E x i∈as) :
    algebraLift E (rootProduct x as)=0 := by
  rw [algebraLift_rootProduct]
  funext i
  specialize h i
  induction as with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.map_cons,List.prod_cons,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply]
    rcases List.mem_cons.mp h with ha | ha
    · rw [ha,Pi.algebraMap_apply,Algebra.algebraMap_self_apply,sub_self,zero_mul]
    · rw [ih ha]; simp

/-- An observable nonzero product imposes a finite-prefix lower bound
on the number of coordinate values in any matching RK model. -/
theorem rootProduct_obstruction {ι : Type*} [Fintype ι]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (E : (ι→K)→ₗ[K] (ι→K)) (q : (ι→K)→ₗ[K] K) (p : ℕ)
    (h : ∀ t,t.order.val≤p → out (algebraWeight D t)=q (algebraWeight E t))
    (C : Stump) {G : ℕ} {x : TreeCombination K} (hx : x∈low K G)
    (as : List K) (ha : ∀ i,algebraLift E x i∈as)
    (hne : algebraRead D out C ((as.map (fun a=>algebraLift D x-algebraMap K B a)).prod)≠0) :
    p<G*as.length+stumpCost C+1 := by
  by_contra hn
  have hz := annihilator_of_prefix D out E q p h C (rootProduct_mem hx as)
      (Nat.le_of_not_gt hn) (coordinate_rootProduct_zero E x as ha)
  rw [algebraLift_rootProduct] at hz
  exact hne hz


section NonSplit

/-- A square-zero element minus a nonzero ground-field scalar is a unit. -/
theorem squareZero_sub_isUnit (v : B) (hv : v*v=0) {a : K} (ha : a≠0) :
    IsUnit (v-algebraMap K B a) := by
  let c := algebraMap K B a
  let d := algebraMap K B a⁻¹
  have hcd : c*d=1 := by
    dsimp [c,d]
    rw [←map_mul,mul_inv_cancel₀ ha,map_one]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-d-d*d*v,?_⟩
  change (v-c)*(-d-d*d*v)=1
  calc
    _ = c*d + (c*d-1)*d*v - d*d*(v*v) := by ring
    _ = 1 := by rw [hv,hcd]; ring

theorem product_isUnit_of_nonzero_scalars (v : B)
    (h : ∀ a : K,a≠0 → IsUnit (v-algebraMap K B a)) (as : List K)
    (ha : (0:K)∉as) : IsUnit ((as.map (fun a=>v-algebraMap K B a)).prod) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.prod_cons]
    apply (h a (fun hz=>ha (hz ▸ List.mem_cons_self))).mul
    exact ih (fun hz=>ha (List.mem_cons_of_mem _ hz))

/-- A square-free product cannot annihilate a nonzero square-zero
element, even though it annihilates all of its sampled coordinate values. -/
theorem squareZero_rootProduct_ne [Nontrivial B] (v : B) (hv : v≠0) (hs : v*v=0)
    (as : List K) (ha : as.Nodup) :
    ((as.map (fun a=>v-algebraMap K B a)).prod)≠0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at ha
    rw [List.map_cons,List.prod_cons]
    by_cases h : a=0
    · subst a
      rw [map_zero,sub_zero]
      have hu := product_isUnit_of_nonzero_scalars v (fun a h=>squareZero_sub_isUnit v hs h) as ha.1
      intro hz
      apply hv
      apply hu.mul_left_inj.mp
      simpa using hz
    · have hu := squareZero_sub_isUnit v hs h
      intro hz
      apply ih ha.2
      apply hu.mul_right_inj.mp
      simpa using hz

/-- Distinct stage values form a square-free annihilator. If every
square-free ground-field polynomial is nonzero on a weight combination
in an observable model, finite-prefix realizations require linearly
many stages. -/
theorem squareFree_stage_bound {ι : Type*} [Fintype ι]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (E : (ι→K)→ₗ[K] (ι→K)) (q : (ι→K)→ₗ[K] K) (p H : ℕ)
    (h : ∀ t,t.order.val≤p → out (algebraWeight D t)=q (algebraWeight E t))
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead D out C v≠0)
    {G : ℕ} {x : TreeCombination K} (hx : x∈low K G)
    (hnon : ∀ as : List K,as.Nodup →
      ((as.map (fun a=>algebraLift D x-algebraMap K B a)).prod)≠0) :
    p<G*Fintype.card ι+H+1 := by
  let S : Finset K := Finset.univ.image (algebraLift E x)
  let as := S.toList
  have ha : ∀ i,algebraLift E x i∈as := by
    intro i
    simp [as,S]
  obtain ⟨C,hC,hread⟩ := hobs _ (hnon as (Finset.nodup_toList S))
  have hb := rootProduct_obstruction D out E q p h C hx as ha hread
  have hc : as.length≤Fintype.card ι := by
    simpa [as,S] using (Finset.card_image_le (s:=Finset.univ) (f:=algebraLift E x))
  have hm := Nat.mul_le_mul_left G hc
  omega

/-- The same obstruction bounds the maximal feasible order independently
of the number of stages over finite ground fields. -/
theorem squareFree_finite_field_bound [Fintype K] {ι : Type*} [Fintype ι]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (E : (ι→K)→ₗ[K] (ι→K)) (q : (ι→K)→ₗ[K] K) (p H : ℕ)
    (h : ∀ t,t.order.val≤p → out (algebraWeight D t)=q (algebraWeight E t))
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead D out C v≠0)
    {G : ℕ} {x : TreeCombination K} (hx : x∈low K G)
    (hnon : ∀ as : List K,as.Nodup →
      ((as.map (fun a=>algebraLift D x-algebraMap K B a)).prod)≠0) :
    p<G*Fintype.card K+H+1 := by
  let S : Finset K := Finset.univ
  let as := S.toList
  have ha : ∀ i,algebraLift E x i∈as := by
    intro i
    simp [as,S]
  obtain ⟨C,hC,hread⟩ := hobs _ (hnon as (Finset.nodup_toList S))
  have hb := rootProduct_obstruction D out E q p h C hx as ha hread
  have hc : as.length=Fintype.card K := by simp [as,S]
  rw [hc] at hb
  omega

/-- Nonzero square-zero weight combinations give the square-free
obstruction over arbitrary ground fields. -/
theorem squareZero_stage_bound [Nontrivial B] {ι : Type*} [Fintype ι]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (E : (ι→K)→ₗ[K] (ι→K)) (q : (ι→K)→ₗ[K] K) (p H : ℕ)
    (h : ∀ t,t.order.val≤p → out (algebraWeight D t)=q (algebraWeight E t))
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead D out C v≠0)
    {G : ℕ} {x : TreeCombination K} (hx : x∈low K G)
    (hv : algebraLift D x≠0) (hs : algebraLift D x*algebraLift D x=0) :
    p<G*Fintype.card ι+H+1 :=
  squareFree_stage_bound D out E q p H h hobs hx (fun as ha=>squareZero_rootProduct_ne _ hv hs as ha)

/-- A field factor containing a value outside the ground field gives
the same obstruction, without any nilpotent hypothesis. -/
theorem fieldFactor_rootProduct_ne {L : Type*} [Field L] [Algebra K L]
    (f : B→ₐ[K] L) (v : B) (hv : ∀ a:K,f v≠algebraMap K L a) (as : List K) :
    ((as.map (fun a=>v-algebraMap K B a)).prod)≠0 := by
  have hn : ∀ as : List K, f ((as.map (fun a=>v-algebraMap K B a)).prod)≠0 := by
    intro as
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,map_sub,AlgHom.commutes]
      exact mul_ne_zero (sub_ne_zero.mpr (hv a)) ih
  intro hz
  exact hn as (by rw [hz,map_zero])



theorem algebraWeight_matrix {ι : Type*} [Fintype ι]
    (A : Matrix ι ι K) (t : FiniteRootedTree) :
    algebraWeight (Graded.mat A) t=Φ t A := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    simp only [algebraWeight,Φ,Graded.mat_apply,ht,hu]

/-- The square-free criterion directly applies to ordinary RK tableaux. -/
theorem squareFree_tableau_stage_bound {ι : Type*} [Fintype ι]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (A : Matrix ι ι K) (b : ι→K) (p H : ℕ)
    (h : ∀ t,t.order.val≤p → out (algebraWeight D t)=b ⬝ᵥΦ t A)
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead D out C v≠0)
    {G : ℕ} {x : TreeCombination K} (hx : x∈low K G)
    (hnon : ∀ as : List K,as.Nodup →
      ((as.map (fun a=>algebraLift D x-algebraMap K B a)).prod)≠0) :
    p<G*Fintype.card ι+H+1 := by
  refine squareFree_stage_bound D out (Graded.mat A) (Graded.row b) p H ?_ hobs hx hnon
  intro t ht
  rw [algebraWeight_matrix,Graded.row_apply]
  exact h t ht

/-- Finite dimensionality makes separating stumps uniformly bounded
in cost. No assumption about the numerical sizes of coefficients is
needed. -/
theorem exists_observation_bound [FiniteDimensional K (B→ₗ[K] K)]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,algebraRead D out C v≠0) :
    ∃ H : ℕ, ∀ v:B,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead D out C v≠0 := by
  classical
  obtain ⟨T,hsub,_,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (Set.range (algebraRead D out))
  have hchoose (f : T) : ∃ C : Stump,algebraRead D out C=f.val :=
    hsub f.property
  choose C hC using hchoose
  let H := Finset.univ.sup (fun f : T=>stumpCost (C f))
  refine ⟨H,fun v hv=>?_⟩
  by_contra hn
  have hz : ∀ f : T,f.val v=0 := by
    intro f
    by_contra hne
    apply hn
    refine ⟨C f,Finset.le_sup (f:=fun f : T=>stumpCost (C f)) (Finset.mem_univ f),?_⟩
    rwa [hC f]
  obtain ⟨c,hc⟩ := hobs v hv
  apply hc
  have hmem : algebraRead D out c∈Submodule.span K (T:Set (B→ₗ[K] K)) := by
    rw [hspan]
    exact Submodule.subset_span ⟨c,rfl⟩
  have hvan : ∀ f : B→ₗ[K] K, f∈Submodule.span K (T:Set (B→ₗ[K] K)) → f v=0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact hz ⟨f,hf⟩
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul a f _ hf => simp [hf]
  exact hvan _ hmem



/-- Every element of the reachable span has a finite-grade representative. -/
theorem exists_filtered_representation (D : B→ₗ[K] B) {v : B}
    (hv : v∈Submodule.span K (Set.range (algebraWeight D))) :
    ∃ G : ℕ, ∃ x : TreeCombination K,x∈low K G ∧ algebraLift D x=v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,rfl⟩ := hv
    exact ⟨t.order.val,atom K t,atom_mem K t (Nat.le_succ _),algebraLift_atom D t⟩
  | zero => exact ⟨0,0,Submodule.zero_mem _,map_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨G,x,hx,he⟩:=hu
    obtain ⟨H,y,hy,hf⟩:=hv
    refine ⟨max G H,x+y,Submodule.add_mem _ (low_mono K (le_max_left _ _) hx)
        (low_mono K (le_max_right _ _) hy),?_⟩
    rw [map_add,he,hf]
  | smul a v _ hv =>
    obtain ⟨G,x,hx,he⟩:=hv
    exact ⟨G,a • x,Submodule.smul_mem _ _ hx,by rw [map_smul,he]⟩

/-- A reachable observable finite algebra with an element on which
every square-free ground-field polynomial is nonzero has a linear
finite-prefix RK stage-count lower bound, independently of sparsity. -/
theorem exists_uniform_stage_bound [FiniteDimensional K (B→ₗ[K] K)]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) (v : B)
    (hreach : v∈Submodule.span K (Set.range (algebraWeight D)))
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,algebraRead D out C v≠0)
    (hnon : ∀ as : List K,as.Nodup → ((as.map (fun a=>v-algebraMap K B a)).prod)≠0) :
    ∃ G H : ℕ, ∀ (s p : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K),
      (∀ t,t.order.val≤p → out (algebraWeight D t)=b ⬝ᵥΦ t A) → p<G*s+H+1 := by
  obtain ⟨G,x,hx,he⟩:=exists_filtered_representation D hreach
  obtain ⟨H,hH⟩:=exists_observation_bound D out hobs
  refine ⟨G,H,fun s p A b h=>?_⟩
  have hh := squareFree_tableau_stage_bound D out A b p H h hH hx
    (fun as ha=>by rw [he]; exact hnon as ha)
  simpa using hh



/-- A finite ground field cannot realize arbitrarily long prefixes
of an observable series with a square-free obstruction. -/
theorem exists_uniform_finite_field_bound [Fintype K] [FiniteDimensional K (B→ₗ[K] K)]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) (v : B)
    (hreach : v∈Submodule.span K (Set.range (algebraWeight D)))
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,algebraRead D out C v≠0)
    (hnon : ∀ as : List K,as.Nodup → ((as.map (fun a=>v-algebraMap K B a)).prod)≠0) :
    ∃ N : ℕ, ∀ (s p : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K),
      (∀ t,t.order.val≤p → out (algebraWeight D t)=b ⬝ᵥΦ t A) → p<N := by
  obtain ⟨G,x,hx,he⟩:=exists_filtered_representation D hreach
  obtain ⟨H,hH⟩:=exists_observation_bound D out hobs
  refine ⟨G*Fintype.card K+H+1,fun s p A b h=>?_⟩
  have hp : ∀ t,t.order.val≤p → out (algebraWeight D t)=
      Graded.row b (algebraWeight (Graded.mat A) t) := by
    intro t ht
    rw [algebraWeight_matrix,Graded.row_apply]
    exact h t ht
  exact squareFree_finite_field_bound D out (Graded.mat A) (Graded.row b) p H hp hH hx
    (fun as ha=>by rw [he]; exact hnon as ha)


end NonSplit

end
end RKResearch.Certified.FilteredStump
