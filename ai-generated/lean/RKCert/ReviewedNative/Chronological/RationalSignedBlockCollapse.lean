module

public import RKCert.ReviewedNative.Chronological.RationalSignedBlockGrowth
public import RKCert.ReviewedNative.Chronological.RationalTerminalErrors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

public section

/-! # A guarded signed-growth collapse on a regular full block -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K]

private theorem exists_attained_signed_max {I : Type*} [Fintype I]
    (u : I → RatFunc K) (nz : u≠0) :
    ∃ d : ℤ, (∀ i, u i=0 ∨ (u i).intDegree≤d) ∧
      ∃ i, u i≠0 ∧ (u i).intDegree=d := by
  classical
  let S := Finset.univ.filter (fun i => u i≠0)
  let D := S.image (fun i => (u i).intDegree)
  have present : ∃ i, u i≠0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨i,hi⟩ := present
  have nonempty : D.Nonempty :=
    ⟨(u i).intDegree,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
  let d := D.max' nonempty
  have entry : d∈D := Finset.max'_mem D nonempty
  obtain ⟨j,hj,hd⟩ := Finset.mem_image.mp entry
  refine ⟨d,fun k => ?_,j,(Finset.mem_filter.mp hj).2,hd⟩
  by_cases h : u k=0
  · exact Or.inl h
  · exact Or.inr (Finset.le_max' D _ (Finset.mem_image.mpr ⟨k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))

private theorem rationalGrowthBelow_finset_sum {I : Type*}
    (s : Finset I) (u : I → RatFunc K) (d : ℤ) (cap : ∀ i∈s, rationalGrowthBelow (u i) d) :
    rationalGrowthBelow (∑ i∈s, u i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Or.inl rfl
  | insert i s notMem ih =>
    rw [Finset.sum_insert notMem]
    exact (cap i (Finset.mem_insert_self i s)).add (ih (fun j hj => cap j (Finset.mem_insert_of_mem hj)))

private theorem rational_const_matrix_mul_below {I J B : Type*} [Fintype J]
    (A : Matrix I J K) (V : Matrix J B (RatFunc K)) (d : ℤ)
    (reg : ∀ i j, rationalGrowthBelow (V i j) d) (i : I) (j : B) :
    rationalGrowthBelow ((A.map (algebraMap K (RatFunc K))*V) i j) d := by
  change rationalGrowthBelow (∑ k, (algebraMap K (RatFunc K)) (A i k)*V k j) d
  apply rationalGrowthBelow_finset_sum
  intro k _
  rw [mul_comm,RatFunc.algebraMap_eq_C]
  simpa only [add_zero] using (reg k j).mul (RatFunc.intDegree_C _).le

private theorem rational_shift_matrix_mul_below {I B : Type*} [Fintype B]
    (G : Matrix B B (RatFunc K)) (regG : ∀ i j, (G i j).intDegree≤0)
    (V : Matrix I B (RatFunc K)) (d : ℤ)
    (reg : ∀ i j, rationalGrowthBelow (V i j) d) (i : I) (j : B) :
    rationalGrowthBelow ((V.map (parameterShift (1:K))*G) i j) d := by
  change rationalGrowthBelow (∑ k, parameterShift (1:K) (V i k)*G k j) d
  exact rationalGrowthBelow_finset_sum _ _ _ (fun k _ =>
    by simpa only [add_zero] using ((reg i k).shift 1).mul (regG k j))

private theorem shifted_right_mul_zero {I B : Type*} [Fintype B] [DecidableEq B]
    (G : Matrix B B (RatFunc K)) (unit : IsUnit G)
    (V : Matrix I B (RatFunc K)) (zero : V.map (parameterShift (1:K))*G=0) : V=0 := by
  have det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp unit
  have z := congrArg (fun A : Matrix I B (RatFunc K) => A*G⁻¹) zero
  rw [Matrix.mul_nonsing_inv_cancel_right G _ det,Matrix.zero_mul] at z
  ext i j
  apply (parameterShift (1:K)).injective
  change parameterShift (1:K) (V i j)=parameterShift (1:K) 0
  rw [map_zero]
  exact congrArg (fun A : Matrix I B (RatFunc K) => A i j) z

/-- The exact regular head and full-block equations have zero moving
state if every nonzero block row is subject to the two-grade clock
prohibition. This handles negative coefficients using signed
attainment; it does not assume real coefficients or a new cutoff. -/
theorem rational_regular_full_block_collapse
    {I J η β : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype η] [Fintype β] [DecidableEq β]
    (T D : Matrix η I K) (Cₐ : Matrix I I K) (L : Matrix J J K) (x : J → K)
    (A F : Matrix J I K) (G : Matrix β β (RatFunc K))
    (H : Matrix I β (RatFunc K)) (V : Matrix J β (RatFunc K))
    (unit : IsUnit G) (regG : ∀ i j, (G i j).intDegree≤0)
    (regV : ∀ i j, (V i j).intDegree≤0)
    (nil : L*L=0) (comm : L*diagonal x=diagonal x*L)
    (detect : Disjoint D.mulVecLin.ker (L*A).mulVecLin.ker)
    (pencil : ∀ j, (fun i => H i j)∈rationalPencilKernel T D 0)
    (guard : ∀ (i : J) (q : ℤ), q≤0 →
      (∀ j, V i j=0 ∨ (V i j).intDegree≤q) →
      (∃ j, V i j≠0 ∧ (V i j).intDegree=q) →
      (∀ j, rationalGrowthBelow (rationalRowShift G (V i) j-RatFunc.C (x i)*V i j) (q-1)) →
      False) :
    let τ := algebraMap K (RatFunc K)
    let s : RatFunc K := RatFunc.X⁻¹
    let SH := H.map (parameterShift (1:K))*G
    let SV := V.map (parameterShift (1:K))*G
    L.map τ*V+A.map τ*H=s • (SV-F.map τ*SH) →
    SV-(diagonal x).map τ*V=F.map τ*(SH-Cₐ.map τ*H) →
    H=0 ∧ V=0 := by
  classical
  intro τ s SH SV primitive clock
  let C := diagonal x
  have affine : C.map τ*V-(RatFunc.X : RatFunc K) • (L.map τ*V)=
      (F*Cₐ).map τ*H+(RatFunc.X : RatFunc K) • (A.map τ*H) := by
    have q := congrArg (fun W : Matrix J β (RatFunc K) => (RatFunc.X : RatFunc K) • W) primitive
    rw [smul_add,smul_smul,mul_inv_cancel₀ RatFunc.X_ne_zero,one_smul] at q
    have step : SV-F.map τ*SH=C.map τ*V-(F*Cₐ).map τ*H := by
      rw [Matrix.map_mul,Matrix.mul_assoc]
      calc
        _ = (SV-C.map τ*V)+C.map τ*V-F.map τ*SH := by abel
        _ = _ := by rw [clock,Matrix.mul_sub]; abel
    rw [step] at q
    calc
      _ = (C.map τ*V-(F*Cₐ).map τ*H) -
        ((RatFunc.X : RatFunc K) • (L.map τ*V)+(RatFunc.X : RatFunc K) • (A.map τ*H))+
        ((F*Cₐ).map τ*H+(RatFunc.X : RatFunc K) • (A.map τ*H)) := by abel
      _ = _ := by rw [q,sub_self,zero_add]
  have h0 : H=0 := by
    by_contra hz
    have nzero : (fun i : I×β => H i.1 i.2)≠0 := by
      intro h
      apply hz
      ext i j
      exact congrFun h (i,j)
    obtain ⟨a,capH,⟨p,j⟩,nz,top⟩ := exists_attained_signed_max _ nzero
    let u := fun i => H i j
    let v := fun i => V i j
    have block : rationalRead C v-(RatFunc.X : RatFunc K) • rationalRead L v =
        rationalRead (F*Cₐ) u+(RatFunc.X : RatFunc K) • rationalRead A u := by
      funext i
      exact congrArg (fun W : Matrix J β (RatFunc K) => W i j) affine
    obtain ⟨k,kNZ,kTop⟩ := affineBlock_grows_two_signed T D C L (F*Cₐ) A nil comm detect
      0 u v (pencil j) block a (fun i => capH (i,j)) ⟨p,nz,top⟩
    have kVal : rationalRead C v k = RatFunc.C (x k)*V k j := by
      change rationalRead (diagonal x) v k=_
      rw [rationalRead_diagonal_apply,RatFunc.smul_eq_C_mul]
    have vk0 : V k j≠0 := by
      intro h
      exact kNZ (by rw [kVal,h,mul_zero])
    have c0 : RatFunc.C (x k)≠0 := by
      intro h
      exact kNZ (by rw [kVal,h,zero_mul])
    rw [kVal,RatFunc.intDegree_mul c0 vk0,RatFunc.intDegree_C,zero_add] at kTop
    have other : (fun i : J×β => V i.1 i.2)≠0 := fun eq => vk0 (congrFun eq (k,j))
    obtain ⟨q,capV,⟨i,m⟩,mi,mq⟩ := exists_attained_signed_max _ other
    have aq : a+1<q := kTop.trans_le ((capV (k,j)).resolve_left vk0)
    have q0 : q≤0 := mq ▸ regV i m
    have small (l : β) : rationalGrowthBelow (rationalRowShift G (V i) l-RatFunc.C (x i)*V i l) (a+1) := by
      have read : (C.map τ*V) i l=RatFunc.C (x i)*V i l := by
        change rationalRead (diagonal x) (fun t => V t l) i=_
        rw [rationalRead_diagonal_apply,RatFunc.smul_eq_C_mul]
      have eq := congrArg (fun W : Matrix J β (RatFunc K) => W i l) clock
      change SV i l-(C.map τ*V) i l=(F.map τ*(SH-Cₐ.map τ*H)) i l at eq
      rw [read] at eq
      change rationalGrowthBelow (SV i l-RatFunc.C (x i)*V i l) (a+1)
      rw [eq]
      have low (i : I) (j : β) : rationalGrowthBelow (H i j) (a+1) :=
        (capH (i,j)).imp id (fun h => Int.lt_add_one_iff.mpr h)
      exact rational_const_matrix_mul_below F (SH-Cₐ.map τ*H) (a+1) (fun p t => by
        change rationalGrowthBelow (SH p t-(Cₐ.map τ*H) p t) (a+1)
        exact (rational_shift_matrix_mul_below G regG H (a+1) low p t).sub
          (rational_const_matrix_mul_below Cₐ H (a+1) low p t)) i l
    exact guard i q q0 (fun l => capV (i,l)) ⟨m,mi,mq⟩ (fun l =>
      (small l).imp id (fun lt => lt.trans_le (by omega)))
  have sz : SH=0 := by
    change H.map (parameterShift (1:K))*G=0
    rw [h0,Matrix.map_zero _ (map_zero _),Matrix.zero_mul]
  have eq : SV=(RatFunc.X : RatFunc K) • (L.map τ*V) := by
    have q := congrArg (fun W : Matrix J β (RatFunc K) => (RatFunc.X : RatFunc K) • W) primitive
    rw [h0,Matrix.mul_zero,add_zero,sz,Matrix.mul_zero,sub_zero,smul_smul,
      mul_inv_cancel₀ RatFunc.X_ne_zero,one_smul] at q
    exact q.symm
  have killed : L.map τ*SV=0 := by
    rw [eq,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.map_mul,nil,
      Matrix.map_zero _ (map_zero _),Matrix.zero_mul,smul_zero]
  have fixed : (L.map τ).map (parameterShift (1:K))=L.map τ := by
    ext i j
    exact (parameterShift (1:K)).commutes (L i j)
  have yZero : (L.map τ*V).map (parameterShift (1:K))*G=0 := by
    rw [Matrix.map_mul,fixed,Matrix.mul_assoc]
    exact killed
  have lz := shifted_right_mul_zero G unit _ yZero
  rw [lz,smul_zero] at eq
  exact ⟨h0,shifted_right_mul_zero G unit V eq⟩

/-- Applying the same collapse to a pivot-zero head only adds its
one literal zero read to the primitive matrix. No row of H or clock
coefficient is changed by this auxiliary read. -/
theorem rational_regular_full_block_collapse_on_pivot
    {I J η β : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype η] [Fintype β] [DecidableEq β]
    (T D : Matrix η I K) (Cₐ : Matrix I I K) (L : Matrix J J K) (x : J → K)
    (A F : Matrix J I K) (G : Matrix β β (RatFunc K))
    (H : Matrix I β (RatFunc K)) (V : Matrix J β (RatFunc K))
    (p : I) (pivot : H p=0)
    (unit : IsUnit G) (regG : ∀ i j, (G i j).intDegree≤0)
    (regV : ∀ i j, (V i j).intDegree≤0)
    (nil : L*L=0) (comm : L*diagonal x=diagonal x*L)
    (detect : Disjoint (D.mulVecLin.ker ⊓ (LinearMap.proj p : (I → K) →ₗ[K] K).ker)
      (L*A).mulVecLin.ker)
    (pencil : ∀ j, (fun i => H i j)∈rationalPencilKernel T D 0)
    (guard : ∀ (i : J) (q : ℤ), q≤0 →
      (∀ j, V i j=0 ∨ (V i j).intDegree≤q) →
      (∃ j, V i j≠0 ∧ (V i j).intDegree=q) →
      (∀ j, rationalGrowthBelow (rationalRowShift G (V i) j-RatFunc.C (x i)*V i j) (q-1)) →
      False) :
    let τ := algebraMap K (RatFunc K)
    let s : RatFunc K := RatFunc.X⁻¹
    let SH := H.map (parameterShift (1:K))*G
    let SV := V.map (parameterShift (1:K))*G
    L.map τ*V+A.map τ*H=s • (SV-F.map τ*SH) →
    SV-(diagonal x).map τ*V=F.map τ*(SH-Cₐ.map τ*H) →
    H=0 ∧ V=0 := by
  classical
  intro τ s SH SV primitive clock
  let P : Matrix Unit I K := fun _ => Pi.single p 1
  let Dt : Matrix (η ⊕ Unit) I K := fun i => Sum.elim D P i
  let Tt : Matrix (η ⊕ Unit) I K := fun i => Sum.elim T (0 : Matrix Unit I K) i
  have pr (v : I → K) : (P *ᵥ v) ()=v p := by
    change (Pi.single p (1:K) : I → K) ⬝ᵥ v=v p
    rw [single_dotProduct,one_mul]
  have signedPr (v : I → RatFunc K) : rationalRead P v ()=v p := by
    rw [rationalRead_apply_sum,Finset.sum_eq_single p]
    · change (Pi.single p (1:K) : I → K) p • v p=v p
      rw [Pi.single_eq_same,one_smul]
    · intro t _ off
      change (Pi.single p (1:K) : I → K) t • v t=0
      rw [Pi.single_eq_of_ne off,zero_smul]
    · simp
  have det : Disjoint Dt.mulVecLin.ker (L*A).mulVecLin.ker := by
    apply Submodule.disjoint_def.mpr
    intro v hv ha
    have z := LinearMap.mem_ker.mp hv
    have dd : D.mulVecLin v=0 := funext (fun i => congrFun z (.inl i))
    have vv : (P *ᵥ v) ()=0 := congrFun z (.inr ())
    rw [pr] at vv
    exact Submodule.disjoint_def.mp detect v ⟨LinearMap.mem_ker.mpr dd,LinearMap.mem_ker.mpr vv⟩ ha
  have pp (j : β) : (fun i => H i j)∈rationalPencilKernel Tt Dt 0 := by
    let v := fun i => H i j
    have eq := (mem_rationalPencilKernel T D 0 v).mp (pencil j)
    apply (mem_rationalPencilKernel Tt Dt 0 v).mpr
    funext i
    cases i with
    | inl i => exact congrFun eq i
    | inr i =>
      change rationalRead (0 : Matrix Unit I K) v i=
        (RatFunc.X+τ 0) * rationalRead P v i
      cases i
      rw [rationalRead_zero,LinearMap.zero_apply,signedPr]
      change 0=(RatFunc.X+τ 0)*H p j
      rw [pivot,Pi.zero_apply,mul_zero]
  exact rational_regular_full_block_collapse Tt Dt Cₐ L x A F G H V unit regG regV nil comm
    det pp guard primitive clock

end RKResearch.Certified.Graded.Chronological
