module

public import RKCert.ReviewedNative.ComplementaryCut
public import RKCert.ReviewedNative.ComplementarySchurRestriction
import RKCert.ReviewedNative.ComplementarySchur
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Lean.Elab.Tactic.Omega

public section

/-! # Actual triangular blocks in filtered zero order -/

namespace RKResearch.Certified.Graded

open Matrix Module
open scoped Classical

private theorem lower_det_unit {K I : Type*} [Field K] [Fintype I] [LinearOrder I] [DecidableEq I]
    (A : Matrix I I K) (lower : A.IsLowerTriangular) (live : ∀ i, A i i≠0) :
    IsUnit A.det := by
  rw [Matrix.det_of_isLowerTriangular A lower,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff]
  exact fun i _ => live i

private theorem lower_mul_diag {K I : Type*} [Field K] [Fintype I] [LinearOrder I]
    (A B : Matrix I I K) (la : A.IsLowerTriangular) (lb : B.IsLowerTriangular) (i : I) :
    (A*B) i i=A i i*B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [lb lt,mul_zero]
    · rw [la gt,zero_mul]
  · simp

private theorem lower_unit_inverse {K I : Type*} [Field K] [Fintype I] [LinearOrder I] [DecidableEq I]
    (A : Matrix I I K) (lower : A.IsLowerTriangular) (unit : ∀ i, A i i=1) :
    A⁻¹.IsLowerTriangular ∧ ∀ i, A⁻¹ i i=1 := by
  have det := lower_det_unit A lower (fun i => (unit i).trans_ne one_ne_zero)
  have inv := lower_triangular_inverse_of_unit_det A lower det
  refine ⟨inv,fun i => ?_⟩
  have eq := congrArg (fun M : Matrix I I K => M i i) (Matrix.nonsing_inv_mul A det)
  rw [lower_mul_diag _ _ inv lower,unit,mul_one,Matrix.one_apply_eq] at eq
  exact eq

private noncomputable def inverseMatrixLinearEquiv {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (det : IsUnit A.det) : (I → K) ≃ₗ[K] (I → K) :=
  { A.mulVecLin with
    invFun := A⁻¹.mulVecLin
    left_inv := fun v => by
      change (A⁻¹.mulVecLin.comp A.mulVecLin) v=v
      rw [← Matrix.mulVecLin_mul,Matrix.nonsing_inv_mul A det,Matrix.mulVecLin_one,LinearMap.id_apply]
    right_inv := fun v => by
      change (A.mulVecLin.comp A⁻¹.mulVecLin) v=v
      rw [← Matrix.mulVecLin_mul,Matrix.mul_nonsing_inv A det,Matrix.mulVecLin_one,LinearMap.id_apply] }

private theorem ordered_cross_product_zero
    {K I J : Type*} [Field K] [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (u : I ↪o J) {n : ℕ} (v : Fin n → J)
    (E : Matrix (Fin n) I K) (C : Matrix I I K) (F : Matrix I (Fin n) K)
    (he : ∀ i j, v i≤u j → E i j=0)
    (hf : ∀ i j, u i≤v j → F i j=0)
    (hc : C.IsLowerTriangular) (i j : Fin n) (ij : v i≤v j) :
    (E*C*F) i j=0 := by
  have head (k : I) (hik : v i≤u k) : (E*C) i k=0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : v i≤u l
    · rw [he _ _ hl,zero_mul]
    · have lt := (lt_of_not_ge hl).trans_le hik
      rw [hc (u.lt_iff_lt.mp lt),mul_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : u k≤v j
  · rw [hf _ _ h,mul_zero]
  · rw [head k (ij.trans (le_of_lt (lt_of_not_ge h))),zero_mul]

variable {K J : Type*} [Field K] [Fintype J] [LinearOrder J]

/-- The implicit positions of a triangular matrix. -/
abbrev SchurImplicit (A : Matrix J J K) := {i : J // A i i≠0}

/-- The retained zero positions, with the original inherited order. -/
abbrev SchurZero (A : Matrix J J K) := {i : J // ¬ A i i≠0}

noncomputable section

private def implicitBlock (A : Matrix J J K) : Matrix (SchurImplicit A) (SchurImplicit A) K :=
  A.submatrix Subtype.val Subtype.val

private def intoImplicit (A : Matrix J J K) {n : ℕ} (e : Fin n ≃o SchurZero A) :
    Matrix (SchurImplicit A) (Fin n) K := A.submatrix Subtype.val (Subtype.val ∘ e)

private def intoZero (A : Matrix J J K) {n : ℕ} (e : Fin n ≃o SchurZero A) :
    Matrix (Fin n) (SchurImplicit A) K := A.submatrix (Subtype.val ∘ e) Subtype.val

private def zeroBlock (A : Matrix J J K) {n : ℕ} (e : Fin n ≃o SchurZero A) :
    Matrix (Fin n) (Fin n) K := A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)

/-- The actual Schur factor on the zero-diagonal sites, in their
inherited order. Its consecutive entries are effective links. -/
def filteredZeroSchur (A : Matrix J J K) {n : ℕ} (e : Fin n ≃o SchurZero A) :
    Matrix (Fin n) (Fin n) K := by
  classical
  exact zeroBlock A e-intoZero A e*(implicitBlock A)⁻¹*intoImplicit A e

/-- The actual lower-unit Schur weight on the filtered zero coordinates. -/
def filteredZeroSchurWeight (A : Matrix J J K) {n : ℕ} (e : Fin n ≃o SchurZero A) :
    Matrix (Fin n) (Fin n) K := by
  classical
  exact 1+intoZero A e*(implicitBlock A)⁻¹*(implicitBlock A)⁻¹*intoImplicit A e

set_option maxHeartbeats 1000000 in
/-- Matrix block grouping transports both Schur kernel ranks
through any literal partition of the coordinate type. -/
private theorem matrix_schur_kernel_finranks
    {K J I Z : Type*} [Field K] [Fintype J] [Fintype I] [Fintype Z]
    [DecidableEq I] [DecidableEq Z]
    (A : Matrix J J K) (σ : I ⊕ Z ≃ J) :
    let u := σ ∘ Sum.inl
    let v := σ ∘ Sum.inr
    let D := A.submatrix u u
    let E := A.submatrix v u
    let F := A.submatrix u v
    let B := A.submatrix v v
    let L := B-E*D⁻¹*F
    let W := 1+E*D⁻¹*D⁻¹*F
    IsUnit D.det → IsUnit W.det →
    finrank K A.mulVecLin.ker=finrank K L.mulVecLin.ker ∧
      finrank K (A*A).mulVecLin.ker=finrank K (L*W⁻¹*L).mulVecLin.ker := by
  classical
  intro u v D E F B L W dUnit wUnit
  let D₀ := inverseMatrixLinearEquiv D dUnit
  let W₀ := inverseMatrixLinearEquiv W wUnit
  let S := (LinearEquiv.funCongrLeft K K σ).trans (LinearEquiv.sumArrowLequivProdArrow I Z K K)
  let T := S.toLinearMap.comp (A.mulVecLin.comp S.symm.toLinearMap)
  have group (x : J → K) : S x=((fun i : I => x (u i)),fun j : Z => x (v j)) := rfl
  have read (x : (I → K) × (Z → K)) :
      (∀ i : I, S.symm x (u i)=x.1 i) ∧ (∀ j : Z, S.symm x (v j)=x.2 j) := by
    have eq := S.apply_symm_apply x
    exact ⟨fun i => congrFun (congrArg Prod.fst eq) i,
      fun j => congrFun (congrArg Prod.snd eq) j⟩
  have splitSum (h : J → K) : (∑ i, h i)=(∑ i : I, h (u i))+(∑ j : Z, h (v j)) := by
    rw [← σ.sum_comp h,Fintype.sum_sum_type]
    rfl
  have blocks (u₀ : I → K) (z₀ : Z → K) :
      T (u₀,z₀)=(D₀ u₀+F.mulVecLin z₀,E.mulVecLin u₀+B.mulVecLin z₀) := by
    let x := S.symm (u₀,z₀)
    have rx := read (u₀,z₀)
    have rI (j : I) : x (u j)=u₀ j := rx.1 j
    have rZ (j : Z) : x (v j)=z₀ j := rx.2 j
    change S (A.mulVecLin x)=_
    rw [group]
    apply Prod.ext
    · funext i
      change (∑ j : J, A (u i) j*x j)=(∑ j : I, A (u i) (u j)*u₀ j)+
        ∑ j : Z, A (u i) (v j)*z₀ j
      rw [splitSum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by rw [rI j]
      · exact Finset.sum_congr rfl fun j _ => by rw [rZ j]
    · funext i
      change (∑ j : J, A (v i) j*x j)=(∑ j : I, A (v i) (u j)*u₀ j)+
        ∑ j : Z, A (v i) (v j)*z₀ j
      rw [splitSum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by rw [rI j]
      · exact Finset.sum_congr rfl fun j _ => by rw [rZ j]
  have schur : L.mulVecLin=B.mulVecLin-E.mulVecLin.comp (D₀.symm.toLinearMap.comp F.mulVecLin) := by
    change (B-E*D⁻¹*F).mulVecLin=_
    have subLin : (B-E*D⁻¹*F).mulVecLin=B.mulVecLin-(E*D⁻¹*F).mulVecLin :=
      LinearMap.ext fun x => Matrix.sub_mulVec _ _ x
    rw [subLin,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,LinearMap.comp_assoc]
    rfl
  have weight (z : Z → K) : W₀ z=z+E.mulVecLin (D₀.symm (D₀.symm (F.mulVecLin z))) := by
    change (1+E*D⁻¹*D⁻¹*F).mulVecLin z=_
    rw [Matrix.mulVecLin_add,Matrix.mulVecLin_one,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
    rfl
  have intertwine (x : J → K) : T (S x)=S (A.mulVecLin x) := by
    change S (A.mulVecLin (S.symm (S x)))=_
    rw [S.symm_apply_apply]
  have intertwine₂ (x : J → K) : (T.comp T) (S x)=S ((A*A).mulVecLin x) := by
    rw [LinearMap.comp_apply,intertwine,intertwine,Matrix.mulVecLin_mul,LinearMap.comp_apply]
  have kerDim (P : (J → K) →ₗ[K] (J → K))
      (Q : ((I → K) × (Z → K)) →ₗ[K] ((I → K) × (Z → K)))
      (comm : ∀ x, Q (S x)=S (P x)) : finrank K P.ker=finrank K Q.ker := by
    have eq : Q.ker.comap S.toLinearMap=P.ker := by
      ext x
      change Q (S x)=0 ↔ P x=0
      rw [comm,← map_zero S]
      exact S.injective.eq_iff
    have image : P.ker.map S.toLinearMap=Q.ker := by
      rw [← eq,Submodule.map_comap_eq_of_surjective S.surjective]
    exact (Submodule.equivMapOfInjective S.toLinearMap S.injective P.ker).finrank_eq.trans
      (congrArg (fun p : Submodule K ((I → K) × (Z → K)) => finrank K p) image)
  obtain ⟨⟨e,_⟩,⟨e₂,_⟩⟩ :=
    block_schur_kernel_projection_equivs T D₀ F.mulVecLin E.mulVecLin B.mulVecLin
      blocks W₀ weight
  have eq₁ := e.finrank_eq
  have eq₂ := e₂.finrank_eq
  have mul : (L*W⁻¹*L).mulVecLin=L.mulVecLin.comp (W⁻¹.mulVecLin.comp L.mulVecLin) := by
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,LinearMap.comp_assoc]
  have invW : W₀.symm.toLinearMap=W⁻¹.mulVecLin := rfl
  rw [← schur] at eq₁
  rw [← schur,invW,← mul] at eq₂
  exact ⟨(kerDim A.mulVecLin T intertwine).trans eq₁,
    (kerDim (A*A).mulVecLin (T.comp T) intertwine₂).trans eq₂⟩

set_option maxHeartbeats 1000000 in
private theorem actual_schur_shapes (A : Matrix J J K)
    (tri : A.IsLowerTriangular) {n : ℕ} (e : Fin n ≃o SchurZero A) :
    let I := SchurImplicit A
    let D := implicitBlock A
    let F := intoImplicit A e
    let E := intoZero A e
    let L := filteredZeroSchur A e
    let W := filteredZeroSchurWeight A e
    let u : I ↪o J := OrderEmbedding.subtype _
    let v : Fin n → J := Subtype.val ∘ e
    D.IsLowerTriangular ∧ IsUnit D.det ∧
      (∀ i j, v i≤u j → E i j=0) ∧ (∀ i j, u i≤v j → F i j=0) ∧
      (∀ i j, i≤j → L i j=0) ∧ W.IsLowerTriangular ∧ ∀ i, W i i=1 := by
  classical
  intro I D F E L W u v
  let B := zeroBlock A e
  have vmono : StrictMono v := fun _ _ h => e.strictMono h
  have dLower : D.IsLowerTriangular := fun {i j} lt => tri (show i.val<j.val from lt)
  have dUnit := lower_det_unit D dLower (fun i => i.property)
  have diLower := lower_triangular_inverse_of_unit_det D dLower dUnit
  have he (i : Fin n) (j : I) (h : v i≤u j) : E i j=0 := by
    change A (v i) j.val=0
    have lt : v i<j.val := lt_of_le_of_ne h (fun eq =>
      (e i).property ((congrArg (fun k : J => A k k) eq).trans_ne j.property))
    exact tri lt
  have hf (i : I) (j : Fin n) (h : u i≤v j) : F i j=0 := by
    change A i.val (v j)=0
    have lt : i.val<v j := lt_of_le_of_ne h (fun eq =>
      (e j).property ((congrArg (fun k : J => A k k) eq.symm).trans_ne i.property))
    exact tri lt
  have strictL (i j : Fin n) (ij : i≤j) : L i j=0 := by
    change B i j-(E*D⁻¹*F) i j=0
    have zero : (E*D⁻¹*F) i j=0 :=
      ordered_cross_product_zero (K := K) (I := I) (J := J) u v E (D⁻¹ : Matrix I I K)
        F he hf diLower i j (vmono.monotone ij)
    rw [zero,sub_zero]
    rcases lt_or_eq_of_le ij with lt|rfl
    · exact tri (vmono lt)
    · exact not_not.mp (e i).property
  have squareLower : (D⁻¹*D⁻¹).IsLowerTriangular := diLower.mul diLower
  have extra (i j : Fin n) (ij : i≤j) : (E*D⁻¹*D⁻¹*F) i j=0 := by
    rw [Matrix.mul_assoc E]
    exact ordered_cross_product_zero (K := K) (I := I) (J := J) u v E (D⁻¹*D⁻¹ : Matrix I I K)
      F he hf squareLower i j (vmono.monotone ij)
  have wLower : W.IsLowerTriangular := by
    intro i j lt
    change (1 : Matrix (Fin n) (Fin n) K) i j+(E*D⁻¹*D⁻¹*F) i j=0
    have ij : i<j := lt
    rw [extra i j ij.le,add_zero,Matrix.one_apply_ne ij.ne]
  have wDiag (i : Fin n) : W i i=1 := by
    change (1 : Matrix (Fin n) (Fin n) K) i i+(E*D⁻¹*D⁻¹*F) i i=1
    rw [extra _ _ le_rfl,add_zero,Matrix.one_apply_eq]
  exact ⟨dLower,dUnit,he,hf,strictL,wLower,wDiag⟩

set_option maxHeartbeats 1000000 in
/-- The literal triangular matrix has the filtered Schur link
budgets for both its original kernel and its original square.
No physically adjacent zero sites are required. -/
theorem lower_triangular_filtered_link_nullity_budgets
    (A : Matrix J J K) (tri : A.IsLowerTriangular) {n : ℕ} (e : Fin n ≃o SchurZero A)
    (links pairs : Finset (Fin n))
    (first : ∀ i ∈ links, ∃ j : Fin n, j.val=i.val+1 ∧ filteredZeroSchur A e j i≠0)
    (second : ∀ i ∈ pairs, i∈links ∧ ∃ j∈links, j.val=i.val+1) :
    finrank K A.mulVecLin.ker≤n-links.card ∧
      finrank K (A*A).mulVecLin.ker≤n-pairs.card := by
  classical
  let I := SchurImplicit A
  let L := filteredZeroSchur A e
  let W := filteredZeroSchurWeight A e
  obtain ⟨_,dUnit,_,_,strictL,wLower,wDiag⟩ := actual_schur_shapes A tri e
  have wUnit := lower_det_unit W wLower (fun i => (wDiag i).trans_ne one_ne_zero)
  obtain ⟨wiLower,wiDiag⟩ := lower_unit_inverse W wLower wDiag
  let σ := ((Equiv.refl I).sumCongr e.toEquiv).trans
    (Equiv.sumCompl (fun i : J => A i i≠0))
  have ranks : finrank K A.mulVecLin.ker=finrank K L.mulVecLin.ker ∧
      finrank K (A*A).mulVecLin.ker=finrank K (L*W⁻¹*L).mulVecLin.ker :=
    matrix_schur_kernel_finranks A σ dUnit wUnit
  obtain ⟨h₁,h₂⟩ := filtered_schur_link_nullity_budgets L W⁻¹ strictL wiLower wiDiag
    links pairs first second
  exact ⟨ranks.1.trans_le h₁,ranks.2.trans_le h₂⟩

private def restrictSumEquiv {I Z J : Type*} (σ : I ⊕ Z ≃ J) (p : J → Prop) :
    ({i : I // p (σ (.inl i))} ⊕ {z : Z // p (σ (.inr z))}) ≃ {i : J // p i} := by
  let f : ({i : I // p (σ (.inl i))} ⊕ {z : Z // p (σ (.inr z))}) → {i : J // p i} :=
    Sum.elim (fun i => ⟨σ (.inl i.val),i.property⟩) (fun z => ⟨σ (.inr z.val),z.property⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (i|i) (j|j) eq
    · have h : σ (.inl i.val)=σ (.inl j.val) := congrArg Subtype.val eq
      exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (σ.injective h)))
    · have h : σ (.inl i.val)=σ (.inr j.val) := congrArg Subtype.val eq
      cases σ.injective h
    · have h : σ (.inr i.val)=σ (.inl j.val) := congrArg Subtype.val eq
      cases σ.injective h
    · have h : σ (.inr i.val)=σ (.inr j.val) := congrArg Subtype.val eq
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (σ.injective h)))
  · intro y
    obtain ⟨x,hx⟩ := σ.surjective y.val
    rcases x with i|z
    · exact ⟨.inl ⟨i,hx.symm ▸ y.property⟩,Subtype.ext hx⟩
    · exact ⟨.inr ⟨z,hx.symm ▸ y.property⟩,Subtype.ext hx⟩

set_option maxHeartbeats 1000000 in
/-- The real triangular square on a physical convex block has
the kernel rank of the restriction of the global corrected Schur
square. No new zero numbering is chosen on that block. -/
theorem lower_triangular_filtered_schur_cut_nullities
    (A : Matrix J J K) (tri : A.IsLowerTriangular) {n : ℕ} (e : Fin n ≃o SchurZero A)
    (side : J → Prop) [DecidablePred side]
    (interval : ∀ {i j k : J}, side i → side j → i≤k → k≤j → side k) :
    let v : Fin n ↪o J := (e.toOrderEmbedding).trans (OrderEmbedding.subtype _)
    let pz := side ∘ v
    let L := filteredZeroSchur A e
    let W := filteredZeroSchurWeight A e
    finrank K (A.toBlock side side).mulVecLin.ker=finrank K (L.toBlock pz pz).mulVecLin.ker ∧
      finrank K ((A*A).toBlock side side).mulVecLin.ker=
        finrank K ((L*W⁻¹*L).toBlock pz pz).mulVecLin.ker := by
  classical
  intro v pz L W
  let I := SchurImplicit A
  let D := implicitBlock A
  let E := intoZero A e
  let F := intoImplicit A e
  let B := zeroBlock A e
  let u : I ↪o J := OrderEmbedding.subtype _
  let pi := side ∘ u
  have vmono := v.strictMono
  obtain ⟨dLower,dUnit,he,hf,strict,wLower,wDiag⟩ := actual_schur_shapes A tri e
  have lLower : L.IsLowerTriangular := fun {_ _} lt => strict _ _ lt.le
  have wUnit := lower_det_unit W wLower (fun i => (wDiag i).trans_ne one_ne_zero)
  have wiLower := lower_triangular_inverse_of_unit_det W wLower wUnit
  let D' := D.toBlock pi pi
  let E' := E.toBlock pz pi
  let F' := F.toBlock pi pz
  let B' := B.toBlock pz pz
  let L' := L.toBlock pz pz
  let W' := W.toBlock pz pz
  have dw : IsUnit D'.det := lower_det_unit D' (fun {i j} lt => dLower (show i.val<j.val from lt))
    (fun i => i.val.property)
  have wlow' : W'.IsLowerTriangular := fun {i j} lt => wLower (show i.val<j.val from lt)
  have ww : IsUnit W'.det := lower_det_unit W' wlow' (fun i => (wDiag i.val).trans_ne one_ne_zero)
  have conv {i j k : Fin n} (hi : pz i) (hj : pz j) (ik : i≤k) (kj : k≤j) : pz k :=
    interval hi hj (vmono.monotone ik) (vmono.monotone kj)
  have wi : (W⁻¹).toBlock pz pz=(W')⁻¹ :=
    lower_triangular_inverse_toBlock_of_interval W wLower wUnit pz conv
  have square : (L*W⁻¹*L).toBlock pz pz=L'*(W')⁻¹*L' := by
    rw [lower_triangular_mul_toBlock_of_interval _ _ (lLower.mul wiLower) lLower pz conv,
      lower_triangular_mul_toBlock_of_interval _ _ lLower wiLower pz conv,wi]
  obtain ⟨lEq,wEq⟩ := filtered_schur_factors_toBlock_of_interval u v D E F B dLower dUnit he hf side interval
  let Lc := B'-E'*D'⁻¹*F'
  let Wc : Matrix {j // pz j} {j // pz j} K := 1+E'*D'⁻¹*D'⁻¹*F'
  have lR : L'=Lc := lEq
  have wR : W'=Wc := wEq
  have wc : IsUnit Wc.det := (congrArg (fun M : Matrix {j // pz j} {j // pz j} K => IsUnit M.det) wR).mp ww
  let σ := ((Equiv.refl I).sumCongr e.toEquiv).trans
    (Equiv.sumCompl (fun i : J => A i i≠0))
  let ρ := restrictSumEquiv σ side
  have ranks : finrank K (A.toBlock side side).mulVecLin.ker=finrank K Lc.mulVecLin.ker ∧
      finrank K (A.toBlock side side*A.toBlock side side).mulVecLin.ker=
        finrank K (Lc*Wc⁻¹*Lc).mulVecLin.ker :=
    matrix_schur_kernel_finranks (A.toBlock side side) ρ dw wc
  have sqRank : (Lc*Wc⁻¹*Lc)=(L*W⁻¹*L).toBlock pz pz := by
    rw [← lR,← wR,← square]
  have physical := lower_triangular_mul_toBlock_of_interval A A tri tri side interval
  exact ⟨ranks.1.trans (congrArg (fun M : Matrix {j // pz j} {j // pz j} K => finrank K M.mulVecLin.ker)
      lR.symm),
    (congrArg (fun M : Matrix {j // side j} {j // side j} K => finrank K M.mulVecLin.ker) physical).trans
      (ranks.2.trans (congrArg (fun M : Matrix {j // pz j} {j // pz j} K => finrank K M.mulVecLin.ker) sqRank))⟩

/-- The actual effective link uses only the intervening implicit
sites. The ambient interval is written closed: both endpoints
have zero diagonal and so are absent from this implicit subtype. -/
def effectiveZeroSchurLink (A : Matrix J J K) (i j : SchurZero A) : K := by
  classical
  let gap (k : SchurImplicit A) := i.val≤k.val ∧ k.val≤j.val
  let Dg := (implicitBlock A).toBlock gap gap
  exact A j.val i.val-
    ∑ k : {k // gap k}, A j.val k.val.val*
      (Dg⁻¹ *ᵥ (fun l : {l // gap l} => A l.val.val i.val)) k

/-- A globally filtered Schur entry agrees with its local gap
solve; no implicit sites outside the two endpoints are used. -/
theorem filteredZeroSchur_apply_eq_gap_link
    (A : Matrix J J K) (tri : A.IsLowerTriangular) {n : ℕ} (e : Fin n ≃o SchurZero A)
    {i j : Fin n} (ij : i≤j) :
    filteredZeroSchur A e j i=effectiveZeroSchurLink A (e i) (e j) := by
  classical
  let I := SchurImplicit A
  let u : I ↪o J := OrderEmbedding.subtype _
  let v : Fin n ↪o J := (e.toOrderEmbedding).trans (OrderEmbedding.subtype _)
  let D := implicitBlock A
  let E := intoZero A e
  let F := intoImplicit A e
  let B := zeroBlock A e
  let side (k : J) := v i≤k ∧ k≤v j
  let pz := side ∘ v
  let pi := side ∘ u
  have conv {a b k : J} (ha : side a) (hb : side b) (ak : a≤k) (kb : k≤b) :
      side k := ⟨ha.1.trans ak,kb.trans hb.2⟩
  obtain ⟨dLower,dUnit,he,hf,_,_,_⟩ := actual_schur_shapes A tri e
  obtain ⟨eq,_⟩ := filtered_schur_factors_toBlock_of_interval u v D E F B dLower dUnit he hf
    side conv
  let c : {k // pz k} := ⟨i,le_rfl,v.monotone ij⟩
  let r : {k // pz k} := ⟨j,v.monotone ij,le_rfl⟩
  let D' := D.toBlock pi pi
  let E' := E.toBlock pz pi
  let F' := F.toBlock pi pz
  have read := congrArg (fun M : Matrix {k // pz k} {k // pz k} K => M r c) eq
  change filteredZeroSchur A e j i=
    A (v j) (v i)-(E'*D'⁻¹*F') r c at read
  rw [Matrix.mul_assoc,Matrix.mul_apply] at read
  exact read

private theorem matrix_rank_add_kernel_card {K P : Type*} [Field K] [Fintype P] (M : Matrix P P K) :
    M.rank+finrank K M.mulVecLin.ker=Fintype.card P :=
  M.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fintype_fun_eq_card ..)

/-- With the same global zero ordering on both physical sides,
at most two consecutive triples can straddle an initial cut.
The resulting square rank plus the paid nullity budget covers
the full physical width. -/
theorem lower_triangular_filtered_link_square_cut_budgets
    (A : Matrix J J K) (tri : A.IsLowerTriangular) {n : ℕ} (e : Fin n ≃o SchurZero A)
    (links pairs : Finset (Fin n))
    (first : ∀ i ∈ links, ∃ j : Fin n, j.val=i.val+1 ∧ filteredZeroSchur A e j i≠0)
    (second : ∀ i ∈ pairs, i∈links ∧ ∃ j∈links, j.val=i.val+1)
    (side : J → Prop) [DecidablePred side]
    (initial : ∀ {i j : J}, i≤j → side j → side i) :
    let pz := side ∘ Subtype.val ∘ e
    let crosses (i : Fin n) := pz i ∧ ∀ j : Fin n, j.val=i.val+2 → ¬pz j
    let loss := (pairs.filter crosses).card
    loss≤2 ∧ Fintype.card J≤n-(pairs.card-loss)+
      (((A*A).toBlock side side).rank+((A*A).toBlock (fun i => ¬side i) (fun i => ¬side i)).rank) := by
  classical
  intro pz crosses loss
  let L := filteredZeroSchur A e
  let W := filteredZeroSchurWeight A e
  let v : Fin n ↪o J := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let S := L*W⁻¹*L
  let kept := pairs.filter fun i => ¬crosses i
  let lost := pairs.filter crosses
  have room (i : Fin n) (hi : i∈pairs) : i.val+2<n := by
    obtain ⟨_,j,hj,ji⟩ := second i hi
    obtain ⟨k,kj,_⟩ := first j hj
    have kn := k.isLt
    omega
  have shift_iff (i : Fin n) (hi : i∈kept) (j : Fin n) (shift : j.val=i.val+2) :
      pz i ↔ pz j := by
    have no := (Finset.mem_filter.mp hi).2
    constructor
    · intro left
      by_contra right
      exact no ⟨left,fun k hk => (Fin.ext (hk.trans shift.symm)).symm ▸ right⟩
    · intro right
      exact initial (v.monotone (show i.val≤j.val by omega)) right
  have lostCap : lost.card≤2 := by
    by_cases empty : lost=∅
    · rw [empty,Finset.card_empty]
      decide
    let m := lost.min' (Finset.nonempty_iff_ne_empty.mpr empty)
    have mLost : m∈lost := Finset.min'_mem _ _
    obtain ⟨mPair,_,cross⟩ := Finset.mem_filter.mp mLost
    let j : Fin n := ⟨m.val+2,room m mPair⟩
    have outside : ¬pz j := cross j rfl
    have incl : lost.map Fin.valEmbedding ⊆ Finset.Ico m.val (m.val+2) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨_,left,_⟩ := Finset.mem_filter.mp hi
      have lo : m.val ≤ i.val := Finset.min'_le _ _ hi
      have high : i.val<m.val+2 := by
        by_contra! over
        exact outside (initial (v.monotone (show j ≤ i from over)) left)
      exact Finset.mem_Ico.mpr ⟨lo,high⟩
    have bound := Finset.card_le_card incl
    rw [Finset.card_map,Nat.card_Ico,Nat.add_sub_cancel_left] at bound
    exact bound
  obtain ⟨_,_,_,_,strict,wLower,wDiag⟩ := actual_schur_shapes A tri e
  obtain ⟨wiLower,wiDiag⟩ := lower_unit_inverse W wLower wDiag
  have keptPairs : ∀ i∈kept, i∈links ∧ ∃ j∈links, j.val=i.val+1 :=
    fun _ h => second _ (Finset.mem_filter.mp h).1
  have leftMin := filtered_schur_pair_rank_on_side L W⁻¹ strict wiLower wiDiag links kept
    first keptPairs pz (fun i hi j adj => (shift_iff i hi j adj).mp)
  have rightMin := filtered_schur_pair_rank_on_side L W⁻¹ strict wiLower wiDiag links kept
    first keptPairs (fun i => ¬pz i) (fun i hi j adj => mt (shift_iff i hi j adj).mpr)
  have leftEq := (lower_triangular_filtered_schur_cut_nullities A tri e side
    (fun _ hj _ kb => initial kb hj)).2
  have rightEq := (lower_triangular_filtered_schur_cut_nullities A tri e (fun i => ¬side i)
    (fun hi _ ia _ h => hi (initial ia h))).2
  change finrank K ((A*A).toBlock side side).mulVecLin.ker=
    finrank K (S.toBlock pz pz).mulVecLin.ker at leftEq
  change finrank K ((A*A).toBlock (fun i => ¬side i) (fun i => ¬side i)).mulVecLin.ker=
    finrank K (S.toBlock (fun i => ¬pz i) (fun i => ¬pz i)).mulVecLin.ker at rightEq
  have a := matrix_rank_add_kernel_card ((A*A).toBlock side side)
  have b := matrix_rank_add_kernel_card ((A*A).toBlock (fun i => ¬side i) (fun i => ¬side i))
  have c := matrix_rank_add_kernel_card (S.toBlock pz pz)
  have d := matrix_rank_add_kernel_card (S.toBlock (fun i => ¬pz i) (fun i => ¬pz i))
  have original : Fintype.card {i // side i}+Fintype.card {i // ¬side i}=Fintype.card J := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl side)
  have filtered : Fintype.card {i // pz i}+Fintype.card {i // ¬pz i}=n := by
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.sumCompl pz)).trans (Fintype.card_fin n)
  have collect := Finset.card_filter_add_card_filter_not (s := kept) pz
  have distribute : lost.card+kept.card=pairs.card :=
    Finset.card_filter_add_card_filter_not (s := pairs) crosses
  change lost.card≤2 ∧ Fintype.card J≤n-(pairs.card-lost.card)+
    (((A*A).toBlock side side).rank+((A*A).toBlock (fun i => ¬side i) (fun i => ¬side i)).rank)
  change (kept.filter pz).card≤(S.toBlock pz pz).rank at leftMin
  change (kept.filter (fun i => ¬pz i)).card≤
    (S.toBlock (fun i => ¬pz i) (fun i => ¬pz i)).rank at rightMin
  exact ⟨lostCap,by omega⟩

/-- Nonzero effective links between consecutive actual zero
diagonals, with no physical adjacency requirement, pay both
Volterra budgets consumed by the complementary word path.
The local link hypothesis is the actual triangular gap solve. -/
theorem volterra_effective_zero_link_budgets
    {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (tri : A.IsLowerTriangular) :
    let M := Matrix.diagonal (nodes A)*A-A*Matrix.diagonal (nodes A)-A*A
    ∀ {n : ℕ} (e : Fin n ≃o SchurZero M) (links pairs : Finset (Fin n)),
    (∀ i ∈ links, ∃ j : Fin n, j.val=i.val+1 ∧ effectiveZeroSchurLink M (e i) (e j)≠0) →
    (∀ i ∈ pairs, i∈links ∧ ∃ j∈links, j.val=i.val+1) →
    (∀ t ≤ s, s≤(zeroDiagonalSites A Finset.univ).card-(pairs.card-2)+volterraCutSquareRank A t) ∧
      finrank K (volterra A).ker≤(zeroDiagonalSites A Finset.univ).card-links.card := by
  classical
  intro M n e links pairs first second
  have low : M.IsLowerTriangular := lowerTriangular_volterraMatrix tri (nodes A)
  have first' (i : Fin n) (hi : i∈links) :
      ∃ j : Fin n, j.val=i.val+1 ∧ filteredZeroSchur M e j i≠0 := by
    obtain ⟨j,ji,nz⟩ := first i hi
    refine ⟨j,ji,?_⟩
    rw [filteredZeroSchur_apply_eq_gap_link M low e (show i ≤ j from by
      show i.val≤j.val
      omega)]
    exact nz
  have diagonal (i : Fin s) : M i i=-(A i i)^2 := volterraMatrix_diagonal tri (nodes A) i
  have tags (i : Fin s) : (¬ M i i≠0) ↔ A i i=0 := by
    rw [not_not,diagonal,neg_eq_zero]
    constructor
    · intro zero
      by_contra h
      exact pow_ne_zero 2 h zero
    · intro z
      rw [z,zero_pow (by decide : 2≠0)]
  have count : n=(zeroDiagonalSites A Finset.univ).card := by
    rw [← Fintype.card_fin n]
    exact (Fintype.card_congr (e.toEquiv.trans (Equiv.subtypeEquivRight tags))).trans
      (Fintype.card_subtype (fun i : Fin s => A i i=0))
  have eqV : volterra A=M.mulVecLin := LinearMap.ext (volterra_apply_eq_mulVec A)
  constructor
  · intro t _
    let head (i : Fin s) := i.val<t
    obtain ⟨loss,paid⟩ := lower_triangular_filtered_link_square_cut_budgets M low e links pairs
      first' second head (fun {i j} ij hj => show i.val < t from (show i.val ≤ j.val from ij).trans_lt hj)
    rw [Fintype.card_fin] at paid
    change s≤n-(pairs.card-_) + volterraCutSquareRank A t at paid
    omega
  · rw [eqV,← count]
    exact (lower_triangular_filtered_link_nullity_budgets M low e links pairs first' second).1

/-- The existing (39,42) complementary rank budgets follow from
39 actual effective links and 38 consecutive effective pairs in
a filtered zero list of length at most 78. No physical adjacency
or Runge–Kutta order condition is needed for the rank charges. -/
theorem volterra_effective_zero_links_39_42
    {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (tri : A.IsLowerTriangular) :
    let M := Matrix.diagonal (nodes A)*A-A*Matrix.diagonal (nodes A)-A*A
    ∀ {n : ℕ} (e : Fin n ≃o SchurZero M) (links pairs : Finset (Fin n)),
    (∀ i ∈ links, ∃ j : Fin n, j.val=i.val+1 ∧ effectiveZeroSchurLink M (e i) (e j)≠0) →
    (∀ i ∈ pairs, i∈links ∧ ∃ j∈links, j.val=i.val+1) →
    (zeroDiagonalSites A Finset.univ).card≤78 → 39≤links.card → 38≤pairs.card →
    (∀ t ≤ s, s≤42+volterraCutSquareRank A t) ∧ finrank K (volterra A).ker≤39 := by
  classical
  intro M n e links pairs first second zeros edges triples
  obtain ⟨cuts,ker⟩ := volterra_effective_zero_link_budgets A tri e links pairs first second
  refine ⟨fun t ht => ?_,?_⟩
  · have paid := cuts t ht
    omega
  · omega

end

end RKResearch.Certified.Graded
