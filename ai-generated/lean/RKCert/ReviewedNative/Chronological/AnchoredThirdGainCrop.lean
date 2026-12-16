module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedClockKernel
import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Lean.Elab.Tactic.Omega

public section

/-! # Cropping the literal last row of the full grade-eighteen block -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

set_option maxHeartbeats 3400000

private theorem crop_four_square_zero_to_three {K I J : Type*} [Field K]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : Matrix J J K) (e : I ↪ J) (last : J)
    (off : ∀ i, e i≠last) (cover : ∀ j, j≠last → ∃ i, e i=j)
    (out : ∀ j, j≠last → B j last=0) (square : B*B=0)
    (rank : finrank K (LinearMap.range B.mulVecLin)=2) (card : Fintype.card I=3) :
    let C := B.submatrix e e
    C*C=0 ∧ finrank K (LinearMap.range C.mulVecLin)=1 ∧ finrank K C.mulVecLin.ker=2 := by
  classical
  intro C
  have sq : C*C=0 := by
    ext i j
    let F := Finset.univ.map e
    have sum : (∑ k∈F, B (e i) k*B k (e j))=∑ k, B (e i) k*B k (e j) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ outside
      have eLast : k=last := by
        by_contra hk
        obtain ⟨h,rfl⟩ := cover k hk
        exact outside (Finset.mem_map.mpr ⟨h, Finset.mem_univ h,rfl⟩)
      rw [eLast,out _ (off i),zero_mul]
    rw [show F=Finset.univ.map e from rfl,Finset.sum_map] at sum
    have e' := congrArg (fun A : Matrix J J K => A (e i) (e j)) square
    exact sum.trans e'
  have nonzero : C≠0 := by
    intro z
    have offRow (i j : J) (hi : i≠last) : B i j=0 := by
      by_cases hj : j=last
      · exact hj.symm ▸ out i hi
      · obtain ⟨i',rfl⟩ := cover i hi
        obtain ⟨j',rfl⟩ := cover j hj
        change C i' j'=0
        rw [z,Matrix.zero_apply]
    let v : J → K := Pi.single last 1
    have into : LinearMap.range B.mulVecLin≤Submodule.span K {v} := by
      rintro _ ⟨w,rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨B.mulVecLin w last,?_⟩
      funext i
      by_cases hi : i=last
      · subst i
        rw [Pi.smul_apply,smul_eq_mul,show v last=1 by simp only [v,Pi.single_eq_same],mul_one]
      · rw [Pi.smul_apply,smul_eq_mul,show v i=0 by simp only [v,Pi.single_eq_of_ne hi],mul_zero]
        change 0=∑ j, B i j*w j
        exact (Finset.sum_eq_zero (fun j _ => by rw [offRow i j hi,zero_mul])).symm
    have dim := Submodule.finrank_mono into
    have size : finrank K (Submodule.span K {v})=1 :=
      finrank_span_singleton (fun e => one_ne_zero (by simpa only [v,Pi.single_eq_same,Pi.zero_apply] using congrFun e last))
    rw [rank,size] at dim
    omega
  have rangeSquare : LinearMap.range C.mulVecLin≤C.mulVecLin.ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (C.mulVecLin.comp C.mulVecLin) v=0
    rw [← Matrix.mulVecLin_mul,sq,Matrix.mulVecLin_zero,LinearMap.zero_apply]
  have lower : 1≤finrank K (LinearMap.range C.mulVecLin) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro zero
    apply nonzero
    apply Matrix.toLin'.injective
    change C.mulVecLin=(0 : Matrix I I K).mulVecLin
    rw [Matrix.mulVecLin_zero]
    exact LinearMap.range_eq_bot.mp zero
  have dim := C.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,card] at dim
  have upper := Submodule.finrank_mono rangeSquare
  exact ⟨sq,by omega,by omega⟩

/-- Cropping the literal last row of the full second central block
preserves full ingress and flatness, and leaves a rank-one
square-zero block. No clock-pair enumeration is needed. -/
theorem ResidualBand.anchored_third_gain_terminal_full_crop
    {K : Type*} [Field K] {a b p c : ℕ} (P : ResidualBand K 17 2)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤18)
    (wide : c=p+4) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    2≤rowIngress T₀ 0 a b →
    let c' := c-1
    let J := PhysicalInterval 18 p c'
    let B := P.primitiveMatrix.submatrix (Subtype.val : J → Fin 18) Subtype.val
    B*B=0 ∧ finrank K (LinearMap.range B.mulVecLin)=1 ∧
    rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c' ∧ rowIngress T₀ 0 p c'=rowIngress T₀ 0 p c := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ c' J B
  let M := P.primitiveMatrix
  let J₀ := PhysicalInterval 18 p c
  let B₀ : Matrix J₀ J₀ K := M.submatrix Subtype.val Subtype.val
  let y₀ (j : J₀) := P.x j.val
  let p₀ := a₀.trans_le (ab.trans bp)
  have pp : p≤c' := by dsimp only [c']; omega
  have cut : c'≤c := Nat.sub_le _ _
  let e : J ↪ J₀ := ⟨fun i => ⟨i.val,i.property.1,i.property.2.trans_le cut⟩,
    fun i j eq => Subtype.ext (congrArg (fun u : J₀ => u.val) eq)⟩
  let j₀ : J₀ := ⟨⟨c',by dsimp only [c']; omega⟩,pp,by dsimp only [c']; omega⟩
  have off (j : J) : e j≠j₀ := fun eq => (Nat.ne_of_lt j.property.2)
    (congrArg (fun i : J₀ => i.val.val) eq)
  have cover (j : J₀) (h : j≠j₀) : ∃ i, e i=j := by
    have h' : j.val.val≠c' := fun eq => h (Subtype.ext (Fin.ext eq))
    have jp := j.property.2
    have hi : j.val.val<c' := by
      dsimp only [c'] at h' ⊢
      omega
    exact ⟨⟨j.val,j.property.1,hi⟩,Subtype.ext rfl⟩
  have out (j : J₀) (h : j≠j₀) : B₀ j j₀=0 := by
    obtain ⟨i,rfl⟩ := cover j h
    exact tri i.val j₀.val i.property.2
  have flag := P.anchored_rows (e := 0) tri origin top
  have paidAt {i : ℕ} (ai : a ≤ i) (id : i≤18) : rowKappa T₀ C₀ 0 i+2+1=i :=
    (P.weak_plateau_detection tri origin top a₀ ab ((bp.trans pc).trans last) flat₁ paid₁ ai id).2.1
  have kp := paidAt (ab.trans bp) (pc.trans last)
  have kc := paidAt (ab.trans (bp.trans pc)) last
  have dense : rowKappa T₀ C₀ 0 c=rowKappa T₀ C₀ 0 p+2*2 := by omega
  have fullRow := AnchoredRows.full_block P.x T₀ M flag tri p₀ pc last flat₂ wide dense
  obtain ⟨full,dimCol,_⟩ := full_block_columns B₀ y₀ fullRow
  have sqMat : B₀*B₀=0 := by
    apply Matrix.toLin'.injective
    change (B₀*B₀).mulVecLin=(0 : Matrix J₀ J₀ K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    exact LinearMap.ext fun v => LinearMap.mem_ker.mp (full.ge (LinearMap.mem_range_self _ v))
  have rank : finrank K (LinearMap.range B₀.mulVecLin)=2 := by
    have z := B₀.mulVecLin.finrank_range_add_finrank_ker
    have four : Fintype.card J₀=4 := by rw [physical_block_card pc last,wide,Nat.add_sub_cancel_left]
    rw [dimCol,finrank_fintype_fun_eq_card,four] at z
    omega
  have three : Fintype.card J=3 := by
    rw [physical_block_card pp (cut.trans last)]
    dsimp only [c']
    omega
  obtain ⟨sqCrop,rankCrop,_⟩ := crop_four_square_zero_to_three B₀ e j₀ off cover out sqMat rank three
  have col0 (i : J₀) : B₀ i j₀=0 := by
    by_cases hi : i=j₀
    · subst i
      have e := congrArg (fun M : Matrix J₀ J₀ K => M j₀ j₀) sqMat
      change (∑ k, B₀ j₀ k*B₀ k j₀)=0 at e
      rw [Finset.sum_eq_single j₀] at e
      · exact (mul_eq_zero.mp e).elim id id
      · intro i _ ne
        rw [out i ne,mul_zero]
      · simp
    · exact out i hi
  let A := rowGraph T₀ 0 c ⊓ rowPrefix K 18 p
  let ρ : (Fin 18 → K) →ₗ[K] (J₀ → K) := LinearMap.funLeft K K Subtype.val
  have inc := (flag.plateau p₀ pc last flat₂).1
  have triM (i j : Fin 18) (h : i.val<j.val+0) : M i j=0 :=
    tri i j (by simpa only [Nat.add_zero] using h)
  have fiber := (rowFlag_plateau_interval_fiber_scoped P.x T₀ M p c 0 pc
    triM Y
    (by simpa only [Nat.sub_zero,rowGraph,Nat.add_zero] using inc) flag.clock
    (fun v hv => flag.recover v (flag.yc hv)) (0:K)).1
  have into : (A.map T₀ ⊔ rowPrefix K 18 p).map ρ≤B₀.vecMulLinear.ker := by
    simpa only [A,ρ,rowGraph,Nat.sub_zero,Nat.add_zero] using fiber
  have cap (v : Fin 18 → K) (hv : v∈A) : T₀ v j₀.val=0 := by
    have memA : T₀ v∈A.map T₀ ⊔ rowPrefix K 18 p :=
      Submodule.mem_sup_left (Submodule.mem_map_of_mem hv)
    have kv : ρ (T₀ v)∈B₀.vecMulLinear.ker := into (Submodule.mem_map_of_mem memA)
    have eqB : B₀.vecMulLinear.ker=LinearMap.range B₀.vecMulLinear := fullRow.1
    obtain ⟨w,hw⟩ := eqB ▸ kv
    have e := congrFun hw j₀
    change (∑ i, w i*B₀ i j₀)=T₀ v j₀.val at e
    rw [Finset.sum_eq_zero (fun i _ => by rw [col0 i,mul_zero])] at e
    exact e.symm
  have fix : rowGraph T₀ 0 c' ⊓ rowPrefix K 18 p=A := by
    apply le_antisymm (inf_le_inf_right _ (rowGraph_mono cut))
    intro v hv
    refine ⟨⟨rowPrefix_mono pp hv.2,?_⟩,hv.2⟩
    change T₀ v∈rowPrefix K 18 (c'+0)
    apply mem_rowPrefix.mpr
    intro j hj
    by_cases jc : j.val<c
    · have eq : j.val=c' := by dsimp only [c'] at hj ⊢; omega
      rw [show j=j₀.val from Fin.ext eq]
      exact cap v hv
    · have hrow := hv.1.2
      change T₀ v∈rowPrefix K 18 (c+0) at hrow
      have hrow' : T₀ v∈rowPrefix K 18 c := hrow
      exact mem_rowPrefix.mp hrow' j jc
  have croppedFlat : rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c' := by
    apply le_antisymm (rowLevel_mono pp)
    exact (rowLevel_mono cut).trans_eq flat₂.symm
  refine ⟨sqCrop,rankCrop,croppedFlat,?_⟩
  rw [rowIngress,rowIngress,fix]

end RKResearch.Certified.Graded.Chronological
