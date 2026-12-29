module
public import RKCert.ReviewedNative.TreeStumpMinimal

@[expose] public section
namespace RKResearch.Certified.PrescribedTreeStump

open RKResearch FiniteRootedTree TreeStumpMinimal
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The column of an arbitrary prescribed complete elementary series. -/
def column (f : FiniteRootedTree→K) (t : FiniteRootedTree) : Stump→K :=
  fun C=>f (C.plug t)

def columnSpan (f : FiniteRootedTree→K) : Submodule K (Stump→K) :=
  Submodule.span K (Set.range (column f))

def col (f : FiniteRootedTree→K) (t : FiniteRootedTree) : columnSpan f :=
  ⟨column f t,Submodule.subset_span ⟨t,rfl⟩⟩

/-- The extension of a tree is a fixed linear shift of stump rows, hence
extends uniquely to the entire column span without any feasibility
assumption. -/
def rowExtension : (Stump→K)→ₗ[K] (Stump→K) where
  toFun v C := v (.extension C)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rowExtension_mem (f : FiniteRootedTree→K) {v : Stump→K}
    (h : v∈columnSpan f) : rowExtension v∈columnSpan f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t,rfl⟩:=hx
      exact Submodule.subset_span ⟨.leaf ◂ t,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy h₁ h₂ =>
      rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul r x hx h =>
      rw [map_smul]; exact Submodule.smul_mem _ r h

def columnStep (f : FiniteRootedTree→K) : columnSpan f→ₗ[K] columnSpan f where
  toFun v := ⟨rowExtension v.val,rowExtension_mem f v.property⟩
  map_add' x y := Subtype.ext (map_add rowExtension x.val y.val)
  map_smul' r x := Subtype.ext (map_smul rowExtension r x.val)

def columnOutput (f : FiniteRootedTree→K) : columnSpan f→ₗ[K] K where
  toFun v := v.val .hole
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem columnStep_col (f : FiniteRootedTree→K) (t : FiniteRootedTree) :
    columnStep f (col f t)=col f (.leaf ◂ t) := rfl

@[simp] theorem columnOutput_col (f : FiniteRootedTree→K) (t : FiniteRootedTree) :
    columnOutput f (col f t)=f t := rfl

/-- A split coordinate realization of the column space respecting rooted
sum and leaf is sufficient. Extension and output are already intrinsic. -/
theorem realizes_of_split {κ : Type*} [Fintype κ] (f : FiniteRootedTree→K)
    (E : columnSpan f≃ₗ[K] (κ→K))
    (h1 : E (col f .leaf)=1)
    (hmul : ∀ t u,E (col f (t#u))=E (col f t)*E (col f u)) :
    ∃ A : Matrix κ κ K, ∃ b : κ→K, ∀ t,b ⬝ᵥΦ t A=f t := by
  let S := E.toLinearMap.comp ((columnStep f).comp E.symm.toLinearMap)
  let O := (columnOutput f).comp E.symm.toLinearMap
  let A := LinearMap.toMatrix' S
  let b : κ→K := fun i=>O (Pi.single i 1)
  have hs (v : κ→K) : A*ᵥv=S v := by
    change Matrix.toLin' (LinearMap.toMatrix' S) v=S v
    rw [Matrix.toLin'_toMatrix']
  have ho (v : κ→K) : b ⬝ᵥv=O v := by
    have hv : (∑ i,v i • (Pi.single i 1 : κ→K))=v := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro h
        exact (h (Finset.mem_univ j)).elim
    conv_rhs=>rw [←hv,map_sum]
    simp [dotProduct,b,mul_comm,map_smul]
  have h (t : FiniteRootedTree) : Φ t A=E (col f t) := by
    induction t with
    | leaf => exact h1.symm
    | butcherProduct t u ht hu =>
      rw [Φ,ht,hu,hs]
      change E (col f t)*E (columnStep f (E.symm (E (col f u))))=_
      rw [E.symm_apply_apply,columnStep_col,←hmul]
      rfl
  refine ⟨A,b,fun t=>?_⟩
  rw [h,ho]
  change columnOutput f (E.symm (E (col f t)))=f t
  rw [E.symm_apply_apply,columnOutput_col]

/-- For an already realized series the prescribed column span is
canonically equivalent to the reduced coordinate algebra. -/
theorem exists_split_of_tableau {ι : Type*} [Fintype ι]
    (A : Matrix ι ι K) (b : ι→K) :
    ∃ E : columnSpan (fun t=>b ⬝ᵥΦ t A)≃ₗ[K] (minimalStages A b→K),
      ∀ t, E (col (fun t=>b ⬝ᵥΦ t A) t)=reductionMap A b (weight A t) := by
  let f : FiniteRootedTree→K := fun t=>b ⬝ᵥΦ t A
  have hS : columnSpan f=(allReads A b).range := pairing_span_eq_range A b
  let E := ((LinearEquiv.ofEq _ _ hS).trans (allReads A b).quotKerEquivRange.symm).trans
    ((Submodule.quotEquivOfEq _ _ (allReads_ker_eq A b)).trans
      ((reductionMap A b).toLinearMap.quotKerEquivOfSurjective (reductionMap_surjective A b)))
  refine ⟨E,fun t=>?_⟩
  have hcol : (LinearEquiv.ofEq _ _ hS) (col f t)=
      ⟨allReads A b (weight A t),LinearMap.mem_range_self _ _⟩ := by
    apply Subtype.ext
    funext C
    exact (read_weight A b C t).symm
  change E (col f t)=reductionMap A b (weight A t)
  simp only [E,LinearEquiv.trans_apply,hcol,LinearMap.quotKerEquivRange_symm_apply_image,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- Exact recognition of complete elementary-weight series by their
finite column spaces. This is stronger than finite rank: the columns must
admit a coordinatewise product with the prescribed rooted-sum law. -/
theorem realizable_iff_split (f : FiniteRootedTree→K) :
    (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) K, ∃ b : Fin s→K, ∀ t,b ⬝ᵥΦ t A=f t) ↔
    (∃ s : ℕ, ∃ E : columnSpan f≃ₗ[K] (Fin s→K),
      E (col f .leaf)=1 ∧ ∀ t u,E (col f (t#u))=E (col f t)*E (col f u)) := by
  constructor
  · rintro ⟨s,A,b,h⟩
    have hf : f=(fun t=>b ⬝ᵥΦ t A) := funext fun t=>(h t).symm
    subst f
    obtain ⟨E,hE⟩ := exists_split_of_tableau A b
    let _ := Fintype.ofFinite (minimalStages A b)
    let e := (Fintype.equivFin (minimalStages A b)).symm
    let L := E.trans (LinearEquiv.funCongrLeft K K e)
    refine ⟨_,L,?_,?_⟩
    · funext j
      change E (col _ .leaf) (e j)=1
      rw [hE]
      change reductionMap A b 1 (e j)=1
      simp
    · intro t u
      funext j
      change E (col _ (t#u)) (e j)=E (col _ t) (e j)*E (col _ u) (e j)
      rw [hE,hE,hE,←weight_mul,map_mul]
      rfl
  · rintro ⟨s,E,h1,hmul⟩
    obtain ⟨A,b,h⟩:=realizes_of_split f E h1 hmul
    exact ⟨s,A,b,h⟩

def stumpCost : Stump→ℕ
  | .hole => 0
  | .extension C => stumpCost C+1
  | .rootedSum C u => stumpCost C+(u.order.val-1)

theorem order_plug (C : Stump) (t : FiniteRootedTree) :
    (C.plug t).order.val=t.order.val+stumpCost C := by
  induction C generalizing t with
  | hole => rfl
  | extension C ih =>
    rw [Stump.plug,ih,stumpCost]
    simp only [order,PNat.add_coe,PNat.one_coe]
    omega
  | rootedSum C u ih =>
    rw [Stump.plug,ih,stumpCost,order_rootedSum,PNat.sub_coe]
    have hu := u.order.pos
    have ht := t.order.pos
    have hsum : (1 : ℕ+) < u.order+t.order := by
      change 1 < (u.order+t.order).val
      rw [PNat.add_coe]
      omega
    simp only [if_pos hsum,PNat.add_coe,PNat.one_coe]
    omega

def shortSeries (t : FiniteRootedTree) : K := if t.order.val≤2 then 1 else 0

theorem shortSeries_column_eq {t u : FiniteRootedTree} (h : t.order.val=u.order.val) :
    column (shortSeries (K:=K)) t=column shortSeries u := by
  funext C
  simp only [column,shortSeries,order_plug,h]

theorem shortSeries_column_zero {t : FiniteRootedTree} (h : 2<t.order.val) :
    column (shortSeries (K:=K)) t=0 := by
  funext C
  simp only [column,shortSeries,order_plug]
  split <;> rename_i h'
  · omega
  · rfl

theorem shortSeries_rank_two : Module.finrank K (columnSpan (shortSeries (K:=K)))=2 := by
  let t : FiniteRootedTree := .leaf ◂ .leaf
  let v : Fin 2→(Stump→K) := ![column shortSeries .leaf,column shortSeries t]
  have hspan : columnSpan (shortSeries (K:=K))=Submodule.span K (Set.range v) := by
    apply le_antisymm
    · rw [columnSpan,Submodule.span_le]
      rintro _ ⟨u,rfl⟩
      have hp := u.order.pos
      by_cases h₁ : u.order.val=1
      · rw [shortSeries_column_eq (u:=.leaf) h₁]
        exact Submodule.subset_span ⟨0,rfl⟩
      · by_cases h₂ : u.order.val=2
        · rw [shortSeries_column_eq (u:=t) h₂]
          exact Submodule.subset_span ⟨1,rfl⟩
        · rw [shortSeries_column_zero (by omega)]
          exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨.leaf,rfl⟩
      · exact Submodule.subset_span ⟨t,rfl⟩
  have hi : LinearIndependent K v := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      have hh := congrFun h .hole
      change (1:K)=0 at hh
      exact one_ne_zero hh
    · intro a h
      have hh := congrFun h (.extension .hole)
      change a*0=(1:K) at hh
      simpa using hh
  rw [hspan,finrank_span_eq_card hi]
  rfl

theorem shortSeries_not_realizable :
    ¬ (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) K, ∃ b : Fin s→K,
      ∀ t,b ⬝ᵥΦ t A=shortSeries t) := by
  intro h
  obtain ⟨s,E,h1,hmul⟩ := (realizable_iff_split shortSeries).mp h
  let t : FiniteRootedTree := .leaf ◂ .leaf
  have hz : col (shortSeries (K:=K)) (t#t)=0 := by
    apply Subtype.ext
    exact shortSeries_column_zero (by decide)
  have hs := hmul t t
  rw [hz,map_zero] at hs
  have hv : E (col (shortSeries (K:=K)) t)=0 := by
    funext i
    have hi := congrFun hs i
    change 0=E (col shortSeries t) i*E (col shortSeries t) i at hi
    exact (mul_eq_zero.mp hi.symm).elim id id
  have ht : col (shortSeries (K:=K)) t=0 := E.map_eq_zero_iff.mp hv
  have hk := congrArg (fun v : columnSpan (shortSeries (K:=K))=>v.val .hole) ht
  change (1 : K)=0 at hk
  exact one_ne_zero hk


end
end RKResearch.Certified.PrescribedTreeStump
