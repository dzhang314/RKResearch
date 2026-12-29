module
public import RKCert.ReviewedNative.PrefixRankCompression
public import RKCert.ReviewedNative.CoverGrid
public import RKCert.ReviewedNative.NilpotentFeedback
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace RKResearch.Certified.FiniteFieldPrefixCodes
open RKResearch FiniteRootedTree PrefixRowModule NilpotentFeedback
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section

/-- At each cutoff a code lists the reduced positive multiplicities
of the lower-cutoff child codes. Unused codes do no harm. -/
@[reducible] def Code (q : ℕ) : ℕ → Type
  | 0 => Fin 1
  | p+1 => Code q p → Fin q

@[instance_reducible] noncomputable def codeFintype (q : ℕ) : (p : ℕ) → Fintype (Code q p)
  | 0 => by change Fintype (Fin 1); infer_instance
  | p+1 => by
      classical
      letI := codeFintype q p
      change Fintype (Code q p → Fin q)
      infer_instance

noncomputable instance (q p : ℕ) : Fintype (Code q p) := codeFintype q p

def reducedExponent (q : ℕ) (hq : 1 < q) (m : ℕ) : Fin q :=
  ⟨if m = 0 then 0 else 1+(m-1) % (q-1),by
    split
    · omega
    · have h := Nat.mod_lt (m-1) (show 0 < q-1 by omega)
      omega⟩

variable {K : Type*} [Field K] [Fintype K]

theorem pow_reducedExponent (x : K) (m : ℕ) :
    x^(reducedExponent (Fintype.card K) Fintype.one_lt_card m).val = x^m := by
  let q := Fintype.card K
  by_cases hm : m = 0
  · simp [reducedExponent,hm]
  · have hq : 1 < q := Fintype.one_lt_card
    have h : m = 1+(m-1)%(q-1)+(q-1)*((m-1)/(q-1)) := by
      have h0 := Nat.mod_add_div (m-1) (q-1)
      omega
    simp only [reducedExponent,if_neg hm]
    change x^(1+(m-1)%(q-1)) = x^m
    by_cases hx : x = 0
    · simp [hx,zero_pow hm]
    · calc
        x^(1+(m-1)%(q-1)) = x^(1+(m-1)%(q-1))*x^((q-1)*((m-1)/(q-1))) := by
          rw [pow_mul,show x^(q-1)=1 from FiniteField.pow_card_sub_one_eq_one x hx,one_pow,mul_one]
        _ = x^m := by rw [←pow_add,←h]

def signature (q : ℕ) (hq : 1 < q) : (p : ℕ) → FiniteRootedTree → Code q p
  | 0 => fun _ => (0 : Fin 1)
  | p+1 => fun t k => reducedExponent q hq (((branches t).map (signature q hq p)).count k)

omit [Fintype K] in
theorem rootMonomial_branches (z : FiniteRootedTree → K) (t : FiniteRootedTree) :
    rootMonomial K z t = ((branches t).map z).prod := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu => simp [rootMonomial,branches,ht,mul_comm]

theorem rootMonomial_signature (p : ℕ) (z : FiniteRootedTree → K)
    (v : Code (Fintype.card K) p → K)
    (h : ∀ u, u.order.val ≤ p →
      z u = v (signature (Fintype.card K) Fintype.one_lt_card p u))
    (t : FiniteRootedTree) (ht : t.order.val ≤ p+1) :
    rootMonomial K z t =
      ∏ k, v k ^ ((signature (Fintype.card K) Fintype.one_lt_card (p+1) t) k).val := by
  classical
  rw [rootMonomial_branches]
  let sig := signature (Fintype.card K) Fintype.one_lt_card p
  have hl : (branches t).map z = ((branches t).map sig).map v := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    exact h u (by have hh := branch_order hu; omega)
  rw [hl,Finset.prod_list_map_count]
  let l := (branches t).map sig
  change (∏ k ∈ l.toFinset, v k ^ l.count k) =
    ∏ k, v k ^ (reducedExponent (Fintype.card K) Fintype.one_lt_card (l.count k)).val
  calc
    (∏ k ∈ l.toFinset, v k ^ l.count k) = ∏ k, v k ^ l.count k := by
      apply Finset.prod_subset (Finset.subset_univ l.toFinset)
      intro k _ hk
      rw [List.count_eq_zero_of_not_mem (by simpa using hk),pow_zero]
    _ = _ := Finset.prod_congr rfl (fun k _ => (pow_reducedExponent (v k) (l.count k)).symm)

def pullCode (p : ℕ) : (Code (Fintype.card K) p → K) →ₗ[K] Prefix K p where
  toFun f := fun t => f (signature (Fintype.card K) Fintype.one_lt_card p t.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem feasible_eq_code_range (p : ℕ) :
    feasible K p = (pullCode (K:=K) p).range := by
  induction p with
  | zero =>
    apply le_antisymm
    · intro f _
      refine ⟨0,funext fun t => ?_⟩
      have ht := t.val.order.pos
      have hp := t.property
      omega
    · exact le_top
  | succ p ih =>
    apply le_antisymm
    · change Submodule.span K _ ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨z,rfl⟩
      obtain ⟨v,hv⟩ := (show z.val ∈ (pullCode (K:=K) p).range from ih ▸ z.property)
      refine ⟨fun a => ∏ k, v k ^ (a k).val,funext fun t => ?_⟩
      change _ = rootMonomial K (extend K z.val) t.val
      symm
      apply rootMonomial_signature
      · intro u hu
        simp only [extend,dif_pos hu]
        exact (congrFun hv ⟨u,hu⟩).symm
      · exact t.property
    · rintro _ ⟨f,rfl⟩
      let x := (Fintype.equivFin K).symm
      obtain ⟨w,hw⟩ := CoverGrid.grid_rows_surjective x x.injective f
      let F : (Code (Fintype.card K) p → Fin (Fintype.card K)) → Prefix K (p+1) :=
        fun y => rootRow K (pullCode (K:=K) p (x ∘ y))
      have hmem (y : Code (Fintype.card K) p → Fin (Fintype.card K)) :
          F y ∈ feasible K (p+1) := by
        apply Submodule.subset_span
        have h : pullCode (K:=K) p (x ∘ y) ∈ feasible K p := by
          rw [ih]
          exact ⟨_,rfl⟩
        exact ⟨⟨_,h⟩,rfl⟩
      have he : (∑ y, w y • F y) = pullCode (K:=K) (p+1) f := by
        funext t
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        change (∑ y, w y * rootMonomial K (extend K (pullCode (K:=K) p (x ∘ y))) t.val) =
          f (signature (Fintype.card K) Fintype.one_lt_card (p+1) t.val)
        have hroot (y : Code (Fintype.card K) p → Fin (Fintype.card K)) :
            rootMonomial K (extend K (pullCode (K:=K) p (x ∘ y))) t.val =
            ∏ k, x (y k) ^ ((signature (Fintype.card K) Fintype.one_lt_card (p+1) t.val) k).val := by
          apply rootMonomial_signature
          · intro u hu
            simp [extend,hu,pullCode]
          · exact t.property
        simp_rw [hroot]
        exact hw _
      rw [←he]
      exact Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ (hmem y))

/-- Only codes actually attained by trees of the given cutoff contribute
to the dimension; the finite ambient code space may be much larger. -/
def RealizedCode (p : ℕ) :=
  Set.range (fun t : {t : FiniteRootedTree // t.order.val ≤ p} =>
    signature (Fintype.card K) Fintype.one_lt_card p t.val)

def classCode (p : ℕ) (t : {t : FiniteRootedTree // t.order.val ≤ p}) :
    RealizedCode (K:=K) p :=
  ⟨signature (Fintype.card K) Fintype.one_lt_card p t.val,⟨t,rfl⟩⟩

def classPull (p : ℕ) : (RealizedCode (K:=K) p → K) →ₗ[K] Prefix K p where
  toFun f := fun t => f (classCode p t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem classPull_injective (p : ℕ) : Function.Injective (classPull (K:=K) p) := by
  intro f g h
  funext c
  obtain ⟨t,ht⟩ := c.property
  have he : classCode (K:=K) p t = c := Subtype.ext ht
  simpa only [classPull,LinearMap.coe_mk,AddHom.coe_mk,he] using congrFun h t

theorem classPull_range (p : ℕ) : (classPull (K:=K) p).range = feasible K p := by
  rw [feasible_eq_code_range]
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    let f (c : Code (Fintype.card K) p) : K := if h : c ∈ RealizedCode (K:=K) p then g ⟨c,h⟩ else 0
    refine ⟨f,funext fun t => ?_⟩
    change f (classCode (K:=K) p t).val = g (classCode p t)
    simp [f,(classCode (K:=K) p t).property]
  · rintro _ ⟨f,rfl⟩
    exact ⟨fun c => f c.val,rfl⟩

/-- The recursive positive-multiplicity normal form completely
characterizes realizable assignments on a finite-field prefix. -/
theorem feasible_iff_equal_codes (p : ℕ) (f : Prefix K p) :
    f ∈ feasible K p ↔
      ∀ t u, classCode (K:=K) p t = classCode (K:=K) p u → f t = f u := by
  rw [←classPull_range]
  constructor
  · rintro ⟨g,rfl⟩ t u h
    change g (classCode p t) = g (classCode p u)
    rw [h]
  · intro h
    let g (c : RealizedCode (K:=K) p) : K := f (Classical.choose c.property)
    refine ⟨g,funext fun t => ?_⟩
    change g (classCode p t) = f t
    apply h
    exact Subtype.ext (Classical.choose_spec (classCode (K:=K) p t).property)

theorem finrank_feasible_eq_code_count (p : ℕ) :
    Module.finrank K (feasible K p) = Nat.card (RealizedCode (K:=K) p) := by
  rw [←classPull_range,LinearMap.finrank_range_of_inj (classPull_injective p)]
  letI : Fintype (RealizedCode (K:=K) p) := Fintype.ofFinite _
  rw [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]


theorem realizable_iff_equal_codes (p : ℕ) (f : Prefix K p) :
    realizable f ↔ ∀ t u, classCode (K:=K) p t = classCode (K:=K) p u → f t = f u :=
  (realizable_iff_mem f).trans (feasible_iff_equal_codes p f)

theorem code_count_upper (p : ℕ) (hp : 0 < p) (a : K) :
    ∃ A : Matrix (Fin (Nat.card (RealizedCode (K:=K) p))) (Fin (Nat.card (RealizedCode (K:=K) p))) K,
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = a) ∧
      (outputMap A p).range = feasible K p := by
  rw [←finrank_feasible_eq_code_count p]
  exact PrefixRankCompression.universal_sdirk_optimal p hp a

theorem code_count_lower (p s : ℕ) (A : Matrix (Fin s) (Fin s) K)
    (h : (outputMap A p).range = feasible K p) :
    Nat.card (RealizedCode (K:=K) p) ≤ s := by
  rw [←finrank_feasible_eq_code_count p]
  exact PrefixRankCompression.universal_width_lower s A h


end
end RKResearch.Certified.FiniteFieldPrefixCodes
