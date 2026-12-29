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

namespace Grid
section Ring
variable {R : Type*} [CommRing R] (q : ℕ) (hq : 1 < q)

theorem rootMonomial_branches (z : FiniteRootedTree → R) (t : FiniteRootedTree) :
    rootMonomial R z t = ((branches t).map z).prod := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu => simp [rootMonomial,branches,ht,mul_comm]

theorem rootMonomial_signature (p : ℕ) (z : FiniteRootedTree → R)
    (v : Code q p → R)
    (h : ∀ u, u.order.val ≤ p →
      z u = v (signature q hq p u))
    (t : FiniteRootedTree) (ht : t.order.val ≤ p+1)
    (hpow : ∀ (x : R) m, m ≤ p → x^(reducedExponent q hq m).val = x^m) :
    rootMonomial R z t =
      ∏ k, v k ^ ((signature q hq (p+1) t) k).val := by
  classical
  rw [rootMonomial_branches]
  let sig := signature q hq p
  have hl : (branches t).map z = ((branches t).map sig).map v := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    exact h u (by have hh := branch_order hu; omega)
  rw [hl,Finset.prod_list_map_count]
  let l := (branches t).map sig
  change (∏ k ∈ l.toFinset, v k ^ l.count k) =
    ∏ k, v k ^ (reducedExponent q hq (l.count k)).val
  calc
    (∏ k ∈ l.toFinset, v k ^ l.count k) = ∏ k, v k ^ l.count k := by
      apply Finset.prod_subset (Finset.subset_univ l.toFinset)
      intro k _ hk
      rw [List.count_eq_zero_of_not_mem (by simpa using hk),pow_zero]
    _ = _ := Finset.prod_congr rfl (fun k _ => (hpow (v k) (l.count k) (by
      have hc : l.count k ≤ l.length := List.count_le_length
      have hb := branches_length t
      have hl : l.length = (branches t).length := by simp [l]
      omega)).symm)

def pullCode (p : ℕ) : (Code q p → R) →ₗ[R] Prefix R p where
  toFun f := fun t => f (signature q hq p t.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem feasible_eq_code_range (x : Fin q → R) (hx : IsUnit (Matrix.vandermonde x).det)
    (p : ℕ) (hpow : ∀ (v : R) m, m < p → v^(reducedExponent q hq m).val = v^m) :
    feasible R p = (pullCode (R:=R) q hq p).range := by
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
    have ih0 := ih (fun v m hm => hpow v m (hm.trans (Nat.lt_succ_self p)))
    apply le_antisymm
    · change Submodule.span R _ ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨z,rfl⟩
      obtain ⟨v,hv⟩ := (show z.val ∈ (pullCode (R:=R) q hq p).range from ih0 ▸ z.property)
      refine ⟨fun a => ∏ k, v k ^ (a k).val,funext fun t => ?_⟩
      change _ = rootMonomial R (extend R z.val) t.val
      symm
      apply rootMonomial_signature q hq
      · intro u hu
        simp only [extend,dif_pos hu]
        exact (congrFun hv ⟨u,hu⟩).symm
      · exact t.property
      · intro v m hm; exact hpow v m (Nat.lt_succ_of_le hm)
    · rintro _ ⟨f,rfl⟩
      obtain ⟨w,hw⟩ := CoverGrid.grid_rows_surjective_unit x hx f
      let F : (Code q p → Fin q) → Prefix R (p+1) :=
        fun y => rootRow R (pullCode (R:=R) q hq p (x ∘ y))
      have hmem (y : Code q p → Fin q) :
          F y ∈ feasible R (p+1) := by
        apply Submodule.subset_span
        have h : pullCode (R:=R) q hq p (x ∘ y) ∈ feasible R p := by
          rw [ih0]
          exact ⟨_,rfl⟩
        exact ⟨⟨_,h⟩,rfl⟩
      have he : (∑ y, w y • F y) = pullCode (R:=R) q hq (p+1) f := by
        funext t
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        change (∑ y, w y * rootMonomial R (extend R (pullCode (R:=R) q hq p (x ∘ y))) t.val) =
          f (signature q hq (p+1) t.val)
        have hroot (y : Code q p → Fin q) :
            rootMonomial R (extend R (pullCode (R:=R) q hq p (x ∘ y))) t.val =
            ∏ k, x (y k) ^ ((signature q hq (p+1) t.val) k).val := by
          apply rootMonomial_signature q hq
          · intro u hu
            simp [extend,hu,pullCode]
          · exact t.property
          · intro v m hm; exact hpow v m (Nat.lt_succ_of_le hm)
        simp_rw [hroot]
        exact hw _
      rw [←he]
      exact Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ (hmem y))

/-- Only codes actually attained by trees of the given cutoff contribute
to the dimension; the finite ambient code space may be much larger. -/
def RealizedCode (p : ℕ) :=
  Set.range (fun t : {t : FiniteRootedTree // t.order.val ≤ p} =>
    signature q hq p t.val)

def classCode (p : ℕ) (t : {t : FiniteRootedTree // t.order.val ≤ p}) :
    RealizedCode q hq p :=
  ⟨signature q hq p t.val,⟨t,rfl⟩⟩

def classPull (p : ℕ) : (RealizedCode q hq p → R) →ₗ[R] Prefix R p where
  toFun f := fun t => f (classCode q hq p t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem classPull_injective (p : ℕ) : Function.Injective (classPull (R:=R) q hq p) := by
  intro f g h
  funext c
  obtain ⟨t,ht⟩ := c.property
  have he : classCode q hq p t = c := Subtype.ext ht
  simpa only [classPull,LinearMap.coe_mk,AddHom.coe_mk,he] using congrFun h t

theorem classPull_range (p : ℕ) :
    (classPull (R:=R) q hq p).range = (pullCode (R:=R) q hq p).range := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    let f (c : Code q p) : R := if h : c ∈ RealizedCode q hq p then g ⟨c,h⟩ else 0
    refine ⟨f,funext fun t => ?_⟩
    change f (classCode q hq p t).val = g (classCode q hq p t)
    simp [f,(classCode q hq p t).property]
  · rintro _ ⟨f,rfl⟩
    exact ⟨fun c => f c.val,rfl⟩

/-- The recursive positive-multiplicity normal form completely
characterizes realizable assignments on a finite-field prefix. -/
theorem feasible_iff_equal_codes (p : ℕ)
    (he : feasible R p = (pullCode (R:=R) q hq p).range) (f : Prefix R p) :
    f ∈ feasible R p ↔
      ∀ t u, classCode q hq p t = classCode q hq p u → f t = f u := by
  rw [he,←classPull_range q hq]
  constructor
  · rintro ⟨g,rfl⟩ t u h
    change g (classCode q hq p t) = g (classCode q hq p u)
    rw [h]
  · intro h
    let g (c : RealizedCode q hq p) : R := f (Classical.choose c.property)
    refine ⟨g,funext fun t => ?_⟩
    change g (classCode q hq p t) = f t
    apply h
    exact Subtype.ext (Classical.choose_spec (classCode q hq p t).property)

/-- Read one representative of each code. This is a left inverse of
the class pullback over any ring. -/
def classRead (p : ℕ) : Prefix R p →ₗ[R] (RealizedCode q hq p → R) where
  toFun f := fun a => f (Classical.choose a.property)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem classRead_pull (p : ℕ) (f : RealizedCode q hq p → R) :
    classRead (R:=R) q hq p (classPull q hq p f) = f := by
  funext a
  change f (classCode q hq p (Classical.choose a.property)) = f a
  congr 1
  exact Subtype.ext (Classical.choose_spec a.property)

/-- Universal width is at least the number of actual classes over
every nonzero commutative ring with a full class space. -/
theorem universal_width_lower_ring [Nontrivial R] (p s : ℕ)
    (A : Matrix (Fin s) (Fin s) R)
    (h : (outputMap A p).range = (classPull (R:=R) q hq p).range) :
    Nat.card (RealizedCode q hq p) ≤ s := by
  letI : Fintype (RealizedCode q hq p) := Fintype.ofFinite _
  let F := (classRead (R:=R) q hq p).comp (outputMap A p)
  have hs : Function.Surjective F := by
    intro f
    obtain ⟨b,hb⟩ : classPull (R:=R) q hq p f ∈ (outputMap A p).range := by
      rw [h]
      exact ⟨f,rfl⟩
    refine ⟨b,?_⟩
    change classRead (R:=R) q hq p (outputMap A p b) = f
    rw [hb,classRead_pull q hq]
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hd
  rwa [Nat.card_eq_fintype_card]


end Ring

section Field
variable {R : Type*} [Field R] (q : ℕ) (hq : 1 < q)

theorem finrank_feasible_eq_code_count (p : ℕ)
    (he : feasible R p = (pullCode (R:=R) q hq p).range) :
    Module.finrank R (feasible R p) = Nat.card (RealizedCode q hq p) := by
  rw [he,←classPull_range q hq,LinearMap.finrank_range_of_inj (classPull_injective q hq p)]
  letI : Fintype (RealizedCode q hq p) := Fintype.ofFinite _
  rw [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

end Field
end Grid

namespace Ordinary
/-- Every root multiplicity in a prefix of cutoff p is strictly below
p, so using max(p,2) codes introduces no multiplicity reduction. -/
def gridSize (p : ℕ) : ℕ := max 2 p

theorem gridSize_large (p : ℕ) : 1 < gridSize p := by
  unfold gridSize
  omega

theorem reducedExponent_eq_of_lt (q : ℕ) (hq : 1 < q) (m : ℕ) (hm : m < q) :
    (reducedExponent q hq m).val = m := by
  by_cases hz : m = 0
  · simp [reducedExponent,hz]
  · have h : m-1 < q-1 := by omega
    simp only [reducedExponent,if_neg hz,Nat.mod_eq_of_lt h]
    omega

/-- Unreduced unordered-tree signatures, independent of the
coefficient ring. -/
abbrev OrdinaryCode (p : ℕ) := Grid.RealizedCode (gridSize p) (gridSize_large p) p

abbrev ordinaryClass (p : ℕ) := Grid.classCode (gridSize p) (gridSize_large p) p

section Ring
variable {R : Type*} [CommRing R]

theorem feasible_eq_ordinary_range (p : ℕ) (x : Fin (gridSize p) → R)
    (hx : IsUnit (Matrix.vandermonde x).det) :
    feasible R p = (Grid.classPull (R:=R) (gridSize p) (gridSize_large p) p).range := by
  rw [Grid.classPull_range]
  apply Grid.feasible_eq_code_range _ _ x hx p
  intro v m hm
  exact congrArg (fun n : ℕ => v^n) (reducedExponent_eq_of_lt (gridSize p) (gridSize_large p) m (by unfold gridSize; omega))

theorem feasible_iff_ordinary_codes (p : ℕ) (x : Fin (gridSize p) → R)
    (hx : IsUnit (Matrix.vandermonde x).det) (f : Prefix R p) :
    f ∈ feasible R p ↔ ∀ t u, ordinaryClass p t = ordinaryClass p u → f t = f u := by
  apply Grid.feasible_iff_equal_codes
  rw [←Grid.classPull_range]
  exact feasible_eq_ordinary_range p x hx

/-- It suffices that (p-1)! is invertible, including in nonreduced
rings. The integer grid 0,...,max(2,p)-1 then has unit differences. -/
theorem integer_grid_unit (p : ℕ) (hp : IsUnit ((p-1).factorial : R)) :
    IsUnit (Matrix.vandermonde (fun i : Fin (gridSize p) => (i.val : R))).det := by
  apply CoverGrid.vandermonde_det_unit_of_differences
  have hfac : IsUnit ((gridSize p-1).factorial : R) := by
    by_cases h : 2 ≤ p
    · simpa [gridSize,max_eq_right h] using hp
    · have hh : gridSize p = 2 := by unfold gridSize; omega
      simp [hh]
  have hpos (i j : Fin (gridSize p)) (hij : i < j) : IsUnit ((j.val : R)-(i.val : R)) := by
    rw [←Nat.cast_sub hij.le]
    have h : j.val-i.val ∣ (gridSize p-1).factorial :=
      Nat.dvd_factorial (by omega) (by have hj := j.isLt; omega)
    obtain ⟨k,hk⟩ := h
    apply isUnit_of_dvd_unit _ hfac
    exact ⟨(k : R),by simpa only [Nat.cast_mul] using congrArg (fun a : ℕ => (a : R)) hk⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hpos i j h
  · have hu := (hpos j i h).neg
    rwa [neg_sub] at hu

theorem feasible_iff_ordinary_codes_of_factorial_unit (p : ℕ)
    (hp : IsUnit ((p-1).factorial : R)) (f : Prefix R p) :
    f ∈ feasible R p ↔ ∀ t u, ordinaryClass p t = ordinaryClass p u → f t = f u :=
  feasible_iff_ordinary_codes p _ (integer_grid_unit p hp) f

theorem ordinary_width_lower_ring [Nontrivial R] (p s : ℕ)
    (x : Fin (gridSize p) → R) (hx : IsUnit (Matrix.vandermonde x).det)
    (A : Matrix (Fin s) (Fin s) R) (h : (outputMap A p).range = feasible R p) :
    Nat.card (OrdinaryCode p) ≤ s := by
  apply Grid.universal_width_lower_ring (gridSize p) (gridSize_large p) p s A
  exact h.trans (feasible_eq_ordinary_range p x hx)


end Ring
section Field
variable {R : Type*} [Field R]

theorem finrank_ordinary (p : ℕ) (x : Fin (gridSize p) → R) (hx : Function.Injective x) :
    Module.finrank R (feasible R p) = Nat.card (OrdinaryCode p) := by
  apply Grid.finrank_feasible_eq_code_count
  rw [←Grid.classPull_range]
  exact feasible_eq_ordinary_range p x
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))

theorem ordinary_width_upper (p : ℕ) (hp : 0 < p) (a : R)
    (x : Fin (gridSize p) → R) (hx : Function.Injective x) :
    ∃ A : Matrix (Fin (Nat.card (OrdinaryCode p))) (Fin (Nat.card (OrdinaryCode p))) R,
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = a) ∧
      (outputMap A p).range = feasible R p := by
  rw [←finrank_ordinary p x hx]
  exact PrefixRankCompression.universal_sdirk_optimal p hp a

theorem ordinary_width_lower (p s : ℕ) (x : Fin (gridSize p) → R) (hx : Function.Injective x)
    (A : Matrix (Fin s) (Fin s) R) (h : (outputMap A p).range = feasible R p) :
    Nat.card (OrdinaryCode p) ≤ s := by
  rw [←finrank_ordinary p x hx]
  exact PrefixRankCompression.universal_width_lower s A h

end Field
end Ordinary

omit [Fintype K] in
theorem rootMonomial_branches (z : FiniteRootedTree → K) (t : FiniteRootedTree) :
    rootMonomial K z t = ((branches t).map z).prod :=
  Grid.rootMonomial_branches z t

theorem rootMonomial_signature (p : ℕ) (z : FiniteRootedTree → K)
    (v : Code (Fintype.card K) p → K)
    (h : ∀ u, u.order.val ≤ p →
      z u = v (signature (Fintype.card K) Fintype.one_lt_card p u))
    (t : FiniteRootedTree) (ht : t.order.val ≤ p+1) :
    rootMonomial K z t =
      ∏ k, v k ^ ((signature (Fintype.card K) Fintype.one_lt_card (p+1) t) k).val :=
  Grid.rootMonomial_signature (Fintype.card K) Fintype.one_lt_card p z v h t ht
    (fun x m _ => pow_reducedExponent x m)

def pullCode (p : ℕ) : (Code (Fintype.card K) p → K) →ₗ[K] Prefix K p :=
  Grid.pullCode (Fintype.card K) Fintype.one_lt_card p

theorem feasible_eq_code_range (p : ℕ) :
    feasible K p = (pullCode (K:=K) p).range :=
  Grid.feasible_eq_code_range (Fintype.card K) Fintype.one_lt_card (Fintype.equivFin K).symm
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (Fintype.equivFin K).symm.injective))
    p (fun x m _ => pow_reducedExponent x m)

def RealizedCode (p : ℕ) := Grid.RealizedCode (Fintype.card K) Fintype.one_lt_card p

def classCode (p : ℕ) (t : {t : FiniteRootedTree // t.order.val ≤ p}) :
    RealizedCode (K:=K) p := Grid.classCode (Fintype.card K) Fintype.one_lt_card p t

def classPull (p : ℕ) : (RealizedCode (K:=K) p → K) →ₗ[K] Prefix K p :=
  Grid.classPull (Fintype.card K) Fintype.one_lt_card p

theorem classPull_injective (p : ℕ) : Function.Injective (classPull (K:=K) p) :=
  Grid.classPull_injective (Fintype.card K) Fintype.one_lt_card p

theorem classPull_range (p : ℕ) : (classPull (K:=K) p).range = feasible K p :=
  (Grid.classPull_range (R:=K) (Fintype.card K) Fintype.one_lt_card p).trans
    (feasible_eq_code_range p).symm

theorem feasible_iff_equal_codes (p : ℕ) (f : Prefix K p) :
    f ∈ feasible K p ↔
      ∀ t u, classCode (K:=K) p t = classCode (K:=K) p u → f t = f u :=
  Grid.feasible_iff_equal_codes (Fintype.card K) Fintype.one_lt_card p (feasible_eq_code_range p) f

theorem finrank_feasible_eq_code_count (p : ℕ) :
    Module.finrank K (feasible K p) = Nat.card (RealizedCode (K:=K) p) :=
  Grid.finrank_feasible_eq_code_count (Fintype.card K) Fintype.one_lt_card p (feasible_eq_code_range p)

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
