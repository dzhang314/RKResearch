module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Data.Finset.Max

public section

namespace RKResearch.Certified.Graded.Chronological

open Module
open scoped BigOperators Matrix

private theorem sumSubtypeOfOutside {I R : Type*} [Fintype I] [AddCommMonoid R]
    (p : I → Prop) [DecidablePred p] (f : I → R) (outside : ∀ i, ¬ p i → f i = 0) :
    (∑ i : {i : I // p i}, f i.val) = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun i => by simp) f]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  exact outside i (fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩))

/-- Cut boundary: a source vanishing strictly before the cut cannot reach a read
vanishing strictly after it when the only boundary self tap is zero. -/
theorem dot_mulVec_eq_zero_of_cut {I R : Type*} [Fintype I] [LinearOrder I]
    [Semiring R] {M : Matrix I I R} {w v : I → R} {j : I}
    (lower : ∀ r c, r < c → M r c = 0) (diag : M j j = 0)
    (ends : ∀ i, j < i → w i = 0) (starts : ∀ i, i < j → v i = 0) :
    dotProduct w (M.mulVec v) = 0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : j < i
  · rw [ends i hi, zero_mul]
  · suffices h : (M.mulVec v) i = 0 by rw [h, mul_zero]
    rw [Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < j
    · rw [starts k hk, mul_zero]
    · have hji : i ≤ j := le_of_not_gt hi
      have hjk : j ≤ k := le_of_not_gt hk
      rcases lt_or_eq_of_le (hji.trans hjk) with hlt | he
      · rw [lower i k hlt, zero_mul]
      · have hkj : k = j := le_antisymm (by rwa [← he]) hjk
        rw [he, hkj, diag, zero_mul]

private theorem lastNonzero {I R : Type*} [Fintype I] [LinearOrder I] [Zero R]
    {v : I → R} (nonzero : v ≠ 0) :
    ∃ j, v j ≠ 0 ∧ ∀ i, j < i → v i = 0 := by
  classical
  have someNonzero : ∃ i, v i ≠ 0 := by
    by_contra h
    apply nonzero
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  let S := Finset.univ.filter (fun i => v i ≠ 0)
  obtain ⟨i, hi⟩ := someNonzero
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := S.max' hS
  refine ⟨j, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_⟩
  intro k hjk
  by_contra hk
  have mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  exact (not_le_of_gt hjk) (Finset.le_max' S k mem)

private theorem earliestLast {I K : Type*} [Fintype I] [LinearOrder I] [Field K]
    (W : Submodule K (I → K)) (nonzero : W ≠ ⊥) :
    ∃ (j : I) (w : I → K), w ∈ W ∧ w j ≠ 0 ∧ (∀ i, j < i → w i = 0) ∧
      ∀ u ∈ W, (∀ i, ¬ i < j → u i = 0) → u = 0 := by
  classical
  let S := Finset.univ.filter (fun j : I =>
    ∃ w ∈ W, w j ≠ 0 ∧ ∀ i, j < i → w i = 0)
  obtain ⟨w, hw, hw₀⟩ := W.ne_bot_iff.mp nonzero
  obtain ⟨i, hi, hstop⟩ := lastNonzero hw₀
  have hS : S.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hi, hstop⟩⟩
  let j := S.min' hS
  obtain ⟨u, hu, hu₀, huEnd⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨j, u, hu, hu₀, huEnd, ?_⟩
  intro x hx vanishes
  by_contra hx₀
  obtain ⟨k, hk, hkEnd⟩ := lastNonzero hx₀
  have hkj : k < j := by
    by_contra bad
    exact hk (vanishes k bad)
  have mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hk, hkEnd⟩
  exact (not_le_of_gt hkj) (Finset.min'_le S k mem)

private theorem finrank_annihilator_range {K X : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X] (f : X →ₗ[K] X) :
    finrank K f.range.dualAnnihilator = finrank K f.ker := by
  have budget := Subspace.finrank_add_finrank_dualAnnihilator_eq f.range
  exact Nat.add_left_cancel (budget.trans f.finrank_range_add_finrank_ker.symm)

/-- If a triangular family can pair every nonzero left/right kernel pair,
their combined dimension cannot exceed the nullity of the original matrix. -/
theorem finrank_add_le_nullity_of_triangular_pairings
    {I K J : Type*} [Fintype I] [LinearOrder I] [Field K]
    (B : Matrix I I K) (lower : ∀ r c, r < c → B r c = 0)
    (V W : Submodule K (I → K)) (right : V ≤ B.mulVecLin.ker)
    (left : W ≤ B.transpose.mulVecLin.ker)
    (M : J → Matrix I I K) (lowerM : ∀ a r c, r < c → M a r c = 0)
    (diagM : ∀ a i, B i i = 0 → M a i i = 0)
    (paid : ∀ v ∈ V, ∀ w ∈ W, v ≠ 0 → w ≠ 0 → ∃ a, dotProduct w ((M a).mulVec v) ≠ 0) :
    finrank K V + finrank K W ≤ finrank K B.mulVecLin.ker := by
  classical
  by_cases hW : W = ⊥
  · rw [hW, finrank_bot, Nat.add_zero]
    exact Submodule.finrank_mono right
  obtain ⟨j, w, hw, hwj, hwEnd, noEarly⟩ := earliestLast W hW
  have wne : w ≠ 0 := fun e => hwj (congrFun e j)
  have pivotDiag : B j j = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp (left hw)) j
    change (∑ k, B k j * w k) = 0 at h
    have e : (∑ k, B k j * w k) = B j j * w j := by
      refine Finset.sum_eq_single j (fun k _ hkj => ?_) (fun h => (h (Finset.mem_univ j)).elim)
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · rw [lower k j hlt, zero_mul]
      · rw [hwEnd k hgt, mul_zero]
    exact (mul_eq_zero.mp (e.symm.trans h)).resolve_right hwj
  let P := {i : I // i < j}
  let Bp : Matrix P P K := B.submatrix Subtype.val Subtype.val
  let clip := LinearMap.funLeft K K (Subtype.val : P → I)
  let f := B.mulVecLin
  let g := Bp.mulVecLin
  have cut (x : I → K) : clip (f x) = g (clip x) := by
    funext i
    change (∑ k : I, B i.val k * x k) = ∑ k : P, B i.val k.val * x k.val
    symm
    refine sumSubtypeOfOutside (fun k : I => k < j) (fun k => B i.val k * x k) ?_
    intro k hk
    rw [lower _ _ (i.property.trans_le (le_of_not_gt hk)), zero_mul]
  let res : V →ₗ[K] g.ker := (clip.comp V.subtype).codRestrict _ (by
    intro x
    rw [LinearMap.mem_ker]
    change g (clip x.val) = 0
    rw [← cut, LinearMap.mem_ker.mp (right x.property), map_zero])
  have injRes : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    change (x : I → K) = 0
    by_contra xne
    obtain ⟨a, ha⟩ := paid _ x.property w hw xne wne
    apply ha
    apply dot_mulVec_eq_zero_of_cut (lowerM a) (diagM a j pivotDiag) hwEnd
    intro i hi
    have z : (res x).val = (0 : P → K) := congrArg Subtype.val hx
    exact congrFun z ⟨i, hi⟩
  let d := dotProductEquiv K I
  let S := g.range.dualAnnihilator
  let lift := clip.dualMap.comp S.subtype
  let L := LinearMap.range lift
  let Wd := W.map d.toLinearMap
  have hL : L ≤ f.range.dualAnnihilator := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨y, rfl⟩
    change x.val (clip (f y)) = 0
    rw [cut]
    have hx := x.property
    change x.val ∈ g.range.dualAnnihilator at hx
    rw [Submodule.mem_dualAnnihilator] at hx
    exact hx _ (LinearMap.mem_range_self g _)
  have hWd : Wd ≤ f.range.dualAnnihilator := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨x, rfl⟩
    change dotProduct u (B.mulVec x) = 0
    rw [← Matrix.dotProduct_transpose_mulVec B x u]
    change dotProduct x (B.transpose.mulVecLin u) = 0
    rw [LinearMap.mem_ker.mp (left hu), dotProduct_zero]
  have disjoint : Disjoint L Wd := Submodule.disjoint_def.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨u, hu, same⟩
    have u0 := noEarly u hu (by
      intro i hi
      have off : clip (Pi.single i (1 : K)) = 0 := by
        funext k
        change Pi.single (M := fun _ : I => K) i (1 : K) k.val = 0
        have hne : k.val ≠ i := by
          intro sameIndex
          apply hi
          rw [← sameIndex]
          exact k.property
        simp only [Pi.single_eq_of_ne hne]
      have read0 : (lift x) (Pi.single i (1 : K)) = 0 := by
        change x.val (clip (Pi.single i (1 : K))) = 0
        rw [off, map_zero]
      have e := congrArg (fun z : Module.Dual K (I → K) => z (Pi.single i (1 : K))) same
      have zero : dotProduct u (Pi.single i (1 : K)) = 0 := e.trans read0
      rwa [dotProduct_single, mul_one] at zero)
    exact same.symm.trans (by rw [u0, map_zero]))
  have injLift : Function.Injective lift :=
    (LinearMap.dualMap_injective_of_surjective
      (LinearMap.funLeft_surjective_of_injective K K (Subtype.val : P → I)
        Subtype.val_injective)).comp Subtype.val_injective
  have leftRank : finrank K L = finrank K g.ker :=
    (LinearMap.finrank_range_of_inj injLift).trans (finrank_annihilator_range g)
  have rankJoin := Submodule.finrank_sup_add_finrank_inf_eq L Wd
  rw [disjoint.eq_bot, finrank_bot, Nat.add_zero] at rankJoin
  have leftBudget := rankJoin.symm.le.trans (Submodule.finrank_mono (sup_le hL hWd))
  rw [d.finrank_map_eq W, finrank_annihilator_range f] at leftBudget
  have rightBudget := LinearMap.finrank_le_finrank_of_injective injRes
  rw [← leftRank] at rightBudget
  exact (Nat.add_le_add_right rightBudget _).trans leftBudget

private theorem mulVecLin_injective_of_lower_diag {I K : Type*}
    [Fintype I] [LinearOrder I] [Field K] (B : Matrix I I K)
    (lower : ∀ i j, i < j → B i j = 0) (diag : ∀ i, B i i ≠ 0) :
    Function.Injective B.mulVecLin := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hn
  obtain ⟨j, hj, before⟩ := lastNonzero (I := Iᵒᵈ) (v := v) hn
  let i : I := j
  have h := congrFun hv i
  change (∑ k : I, B i k * v k) = 0 at h
  have single : (∑ k : I, B i k * v k) = B i i * v i := by
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)
    rcases lt_or_gt_of_ne hk with hki | hik
    · rw [before k hki, mul_zero]
    · rw [lower i k hik, zero_mul]
  exact (mul_ne_zero (diag i) hj) (single.symm.trans h)

/-- Restrict a right-kernel vector to the strict prefix and its last zero
coordinate. Rows through the zero coordinate are all the prefix constraints;
the trailing coordinates are uniquely forced. -/
theorem kernel_equiv_prefixPivot_of_last_zero {I K : Type*}
    [Fintype I] [LinearOrder I] [Field K] (B : Matrix I I K)
    (lower : ∀ i j, i < j → B i j = 0) (z : I) (zero : B z z = 0)
    (live : ∀ i, z < i → B i i ≠ 0) :
    let P := {i : I // i < z}
    let Q := {i : I // i ≤ z}
    let C : Matrix Q P K := B.submatrix Subtype.val Subtype.val
    ∃ e : B.mulVecLin.ker ≃ₗ[K] (C.mulVecLin.ker × K),
      ∀ v, (e v).1.val = (fun i : P => v.val i.val) ∧ (e v).2 = v.val z := by
  classical
  let P := {i : I // i < z}
  let Q := {i : I // i ≤ z}
  let S := {i : I // z < i}
  let F := B.mulVecLin
  let C : Matrix Q P K := B.submatrix Subtype.val Subtype.val
  let G := C.mulVecLin
  let T : Matrix S S K := B.submatrix Subtype.val Subtype.val
  let H := T.mulVecLin
  let clip := LinearMap.funLeft K K (Subtype.val : P → I)
  let tail := LinearMap.funLeft K K (Subtype.val : S → I)
  change ∃ e : F.ker ≃ₗ[K] (G.ker × K),
    ∀ v, (e v).1.val = (fun i : P => v.val i.val) ∧ (e v).2 = v.val z
  have front (v : I → K) (i : Q) : G (clip v) i = F v i.val := by
    change (∑ j : P, B i.val j.val * v j.val) = ∑ j : I, B i.val j * v j
    refine sumSubtypeOfOutside (fun j : I => j < z) (fun j => B i.val j * v j) ?_
    intro j hj
    have hzj : z ≤ j := le_of_not_gt hj
    rcases lt_or_eq_of_le (i.property.trans hzj) with hij | hij
    · rw [lower _ _ hij, zero_mul]
    · have hiz : i.val = z := le_antisymm i.property (by rwa [hij])
      rw [hiz, hij.symm.trans hiz, zero, zero_mul]
  have back (v : I → K) (off : ∀ j, ¬ z < j → v j = 0) (i : S) :
      H (tail v) i = F v i.val := by
    change (∑ j : S, B i.val j.val * v j.val) = ∑ j : I, B i.val j * v j
    refine sumSubtypeOfOutside (fun j : I => z < j) (fun j => B i.val j * v j) ?_
    intro j hj
    rw [off j hj, mul_zero]
  have H_inj : Function.Injective H :=
    mulVecLin_injective_of_lower_diag T (fun i j hij => lower i.val j.val hij)
      (fun i => live i.val i.property)
  have H_surj : Function.Surjective H := LinearMap.surjective_of_injective H_inj
  let first : F.ker →ₗ[K] G.ker := (clip.comp F.ker.subtype).codRestrict _ (by
    intro v
    rw [LinearMap.mem_ker]
    funext i
    change G (clip v.val) i = 0
    exact (front v.val i).trans (congrFun (LinearMap.mem_ker.mp v.property) i.val))
  let pivot : F.ker →ₗ[K] K :=
    { toFun := fun v => v.val z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let read := first.prod pivot
  have read_inj : Function.Injective read := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hp : clip v.val = 0 := congrArg (fun a : G.ker × K => a.1.val) hv
    have hz : v.val z = 0 := congrArg Prod.snd hv
    have off (i : I) (hi : ¬ z < i) : v.val i = 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt hi) with hlt | he
      · exact congrFun hp ⟨i, hlt⟩
      · rw [he, hz]
    have ht : tail v.val = 0 := by
      apply H_inj
      rw [map_zero]
      funext i
      exact (back v.val off i).trans (congrFun (LinearMap.mem_ker.mp v.property) i.val)
    apply Subtype.ext
    change v.val = 0
    funext i
    by_cases hi : z < i
    · exact congrFun ht ⟨i, hi⟩
    · exact off i hi
  have read_surj : Function.Surjective read := by
    rintro ⟨u, a⟩
    let init : I → K := fun i => if h : i < z then u.val ⟨i, h⟩ else if i = z then a else 0
    obtain ⟨w, hw⟩ := H_surj (fun i => -(F init) i.val)
    let extra : I → K := fun i => if h : z < i then w ⟨i, h⟩ else 0
    let v := init + extra
    have hv_pre : clip v = u.val := by
      funext i
      have hnot : ¬ z < i.val := not_lt_of_ge i.property.le
      change init i.val + extra i.val = u.val i
      simp only [init, extra, dite_eq_left i.property, dite_eq_right hnot, add_zero]
    have hv_z : v z = a := by
      change init z + extra z = a
      simp [init, extra]
    have extra_tail : tail extra = w := by
      funext i
      change extra i.val = w i
      simp only [extra, dite_eq_left i.property]
    have extra_off (i : I) (hi : ¬ z < i) : extra i = 0 := by
      simp only [extra, dite_eq_right hi]
    have hv : v ∈ F.ker := by
      rw [LinearMap.mem_ker]
      funext i
      change F v i = 0
      by_cases hi : z < i
      · have hextra : F extra i = -(F init) i := by
          rw [← back extra extra_off ⟨i, hi⟩, extra_tail]
          exact congrFun hw ⟨i, hi⟩
        change F (init + extra) i = 0
        rw [map_add, Pi.add_apply, hextra, add_neg_cancel]
      · rw [← front v ⟨i, le_of_not_gt hi⟩, hv_pre]
        exact congrFun (LinearMap.mem_ker.mp u.property) ⟨i, le_of_not_gt hi⟩
    exact ⟨⟨v, hv⟩, Prod.ext (Subtype.ext hv_pre) hv_z⟩
  exact ⟨LinearEquiv.ofBijective read ⟨read_inj, read_surj⟩, fun _ => ⟨rfl, rfl⟩⟩

end RKResearch.Certified.Graded.Chronological
