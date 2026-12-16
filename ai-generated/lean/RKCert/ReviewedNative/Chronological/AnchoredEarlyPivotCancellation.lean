module

public import RKCert.ReviewedNative.Chronological.AnchoredEarlyHeadClockLift
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalGuardedDegree
public import RKCert.ReviewedNative.Chronological.AnchoredEarlyPivotCorrection
public import RKCert.ReviewedNative.Chronological.AnchoredEarlyPivotCoupling
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixProjection
public import RKCert.ReviewedNative.Chronological.RationalEarlyPivotCancellation
import RKCert.ReviewedNative.Chronological.AnchoredRegularPrefixErrors
import RKCert.ReviewedNative.Chronological.RationalSignedBlockCollapse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Actual early-pivot cancellation on the preceding full block -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

variable {K : Type*} [Field K]

set_option maxHeartbeats 1500000

private theorem constant_mul_outer {I J β : Type*} [Fintype J]
    (A : Matrix I J K) (w : J → K) (l : β → RatFunc K) :
    let τ := algebraMap K (RatFunc K)
    A.map τ*vecMulVec (τ ∘ w) l=vecMulVec (τ ∘ A.mulVecLin w) l := by
  intro τ
  rw [Matrix.mul_vecMulVec]
  congr 1
  funext i
  exact (RingHom.map_mulVec τ A w i).symm

private theorem constant_diag_mul {I β : Type*} [Fintype I] [DecidableEq I]
    (x : I → K) (U : Matrix I β (RatFunc K)) (i : I) (j : β) :
    ((diagonal x).map (algebraMap K (RatFunc K))*U) i j=
      (algebraMap K (RatFunc K)) (x i)*U i j := by
  change rationalRead (diagonal x) (fun k => U k j) i=_
  rw [rationalRead_diagonal_apply,Algebra.smul_def]

private theorem ResidualBand.early_pivot_cancellation_on_paid_regular_prefix
    {β : Type*} [Fintype β] [DecidableEq β]
    {d g a b : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a0 : 0<a) (ab : a≤b) (bl : b≤d+1)
    (w wX : Fin (d+1) → K) (hw : w∈P.W) (hwX : wX∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let J := PhysicalInterval (d+1) a b
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let y : J → K := fun j => P.x j.val
    rowGraph T₀ 0 b≤rowGraph T₀ 0 a ⊔ Y →
    LinearMap.range B.vecMulLinear=(rowGraph T₀ 0 b ⊔ rowPrefix K (d+1) a).map ρ →
    B.mulVecLin.ker=LinearMap.range B.mulVecLin →
    (∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v) →
    (prefixPrimitive P.primitiveMatrix P.W b).ker.map (physicalPrefixRestriction ab)=
      K ∙ (fun i : PhysicalPrefix (d+1) a => w i.val) →
    finrank K (prefixErrors P.W a)=finrank K (prefixErrors P.W b) →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    (∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) →
    let I := PhysicalPrefix (d+1) b
    ∀ (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let LB := (Module.finBasis K ((I → K) ⧸ prefixErrors P.W b)).equivFun
    let QB := (LB.toLinearMap.comp (prefixErrors P.W b).mkQ).toMatrix'
    let DB := (LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b)).toMatrix'
    let TB := (LB.toLinearMap.comp (prefixClock P.x P.W b)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i j, (U i j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (TB.map τ)*U=(RatFunc.X : RatFunc K) • (DB.map τ*U) →
    (QB.map τ)*U.map (parameterShift (1:K))*G=TB.map τ*U →
    IsUnit (G.map infinityResidue) →
    (infinityResidue ∘ U (physicalPrefixInclusion ab p))≠0 →
    let h := physicalPrefixInclusion (n := d+1) ab
    let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*U (h p) j
    let V := U-vecMulVec (τ ∘ (fun i : I => w i.val)) l
    (∀ i : Fin (d+1), i.val<b → P.x i*w i=wX i) ∧
    (IsUnit G →
      (∀ (i : I) (q : ℤ), q≤0 →
        (∀ j, V i j=0 ∨ (V i j).intDegree≤q) →
        (∃ j, V i j≠0 ∧ (V i j).intDegree=q) →
        (∀ j, rationalGrowthBelow
          (rationalRowShift G (V i) j-RatFunc.C (P.x i.val)*V i j) (q-1)) → False) →
      (infinityResidue ∘ l≠0) ∧ V=0) := by
  classical
  intro T₀ C₀ Y J ρ B y flat img full comm headLine equal invisible hp clockLift I U G LB QB DB TB τ
    regU regG pen tr unit live
  let A := PhysicalPrefix (d+1) a
  let h := physicalPrefixInclusion (n := d+1) ab
  let f := physicalIntervalInclusion (n := d+1) (c := b) a0
  let LA := (Module.finBasis K ((A → K) ⧸ prefixErrors P.W a)).equivFun
  let QA := (LA.toLinearMap.comp (prefixErrors P.W a).mkQ).toMatrix'
  let DA := (LA.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W a)).toMatrix'
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_physicalPrefix_error_lift P.W ab
    (prefix_errors_disjoint_of_equal_finrank P.W ab equal)
  let F := E.toMatrix'.submatrix f id
  let M : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let L : Matrix J J K := M.submatrix f f
  let A₀ : Matrix J A K := M.submatrix f h
  let A₁ : Matrix A A K := M.submatrix h h
  let Cpl := A₀-F*A₁
  let x : I → K := fun i => P.x i.val
  let xA : A → K := x ∘ h
  let xJ : J → K := x ∘ f
  let C := diagonal xJ
  let Cₐ := diagonal xA
  let CX := diagonal x
  have ⟨qbPrim,qbClk⟩ : QB*M=DB ∧ QB*CX=TB :=
    physicalPrefix_reads_as_products P.primitiveMatrix P.x P.W LB
  have qaPrim : QA*A₁=DA :=
    (physicalPrefix_reads_as_products P.primitiveMatrix P.x P.W LA).1
  change L.mulVecLin.ker=LinearMap.range L.mulVecLin at full
  change ∀ v, L.mulVecLin (xJ*v)=xJ*L.mulVecLin v at comm
  have clockMap : C.mulVecLin=LinearMap.mulLeft K xJ := LinearMap.ext (fun v =>
    funext (Matrix.mulVec_diagonal xJ v))
  have nil : L*L=0 := by
    apply Matrix.toLin'.injective
    change (L*L).mulVecLin=(0 : Matrix J J K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    exact LinearMap.ext (fun v => LinearMap.mem_ker.mp (full.ge (LinearMap.mem_range_self _ v)))
  have commute : L*C=C*L := by
    apply Matrix.toLin'.injective
    change (L*C).mulVecLin=(C*L).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,clockMap]
    exact LinearMap.ext comm
  have dk : DA.mulVecLin.ker=(prefixPrimitive P.primitiveMatrix P.W a).ker := by
    have eq : DA.mulVecLin=LA.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W a) :=
      LinearMap.ext (fun v => LinearMap.toMatrix'_mulVec _ v)
    rw [eq,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr LA.injective)]
  have detect : Disjoint (DA.mulVecLin.ker ⊓ (LinearMap.proj p : (A → K) →ₗ[K] K).ker)
      (L*Cpl).mulVecLin.ker := by
    rw [dk]
    exact early_pivot_zero_coupling_detect_of_head_line P.primitiveMatrix tri P.W ab a0 p
      (fun i => w i.val) hp headLine full E into sectionOn
  let wB : I → K := fun i => w i.val
  let wXB : I → K := fun i => wX i.val
  let δB : I → K := fun i => P.x i.val*w i.val-wX i.val
  let δ : J → K := δB ∘ f
  obtain ⟨headZero,kill⟩ := P.early_pivot_correction_kernel_of_row_image origin top tri ab
    w wX hw hwX flat invisible clockLift img
  change δ∈L.mulVecLin.ker at kill
  let σ := parameterShift (1:K)
  let s : RatFunc K := RatFunc.X⁻¹
  let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹) * U (h p) j
  have regl (j : β) : (l j).intDegree≤0 := by
    change ((algebraMap K (RatFunc K)) ((w p.val)⁻¹) * U (h p) j).intDegree≤0
    rw [RatFunc.algebraMap_eq_C]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (regU (h p) j)
  have livel : infinityResidue ∘ l≠0 := by
    intro zero
    apply live
    funext j
    have zz := congrFun zero j
    change infinityResidue ((algebraMap K (RatFunc K)) ((w p.val)⁻¹) * U (h p) j)=0 at zz
    rw [RatFunc.algebraMap_eq_C,infinityResidue_mul (RatFunc.intDegree_C _).le (regU (h p) j),
      infinityResidue_const] at zz
    exact (mul_eq_zero.mp zz).resolve_left (inv_ne_zero hp)
  let Y := vecMulVec (τ ∘ wB) l
  let V := U-Y
  let SH (V : Matrix I β (RatFunc K)) := V.map σ*G
  have wCol : QB.mulVecLin wB=0 := by
    have wMem : wB∈prefixErrors P.W b := ⟨w,hw,rfl⟩
    change ((LB.toLinearMap.comp (prefixErrors P.W b).mkQ).toMatrix') *ᵥ wB=0
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr wMem,LinearEquiv.coe_coe,map_zero]
  have wXCol : QB.mulVecLin wXB=0 := by
    have wXMem : wXB∈prefixErrors P.W b := ⟨wX,hwX,rfl⟩
    change ((LB.toLinearMap.comp (prefixErrors P.W b).mkQ).toMatrix') *ᵥ wXB=0
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr wXMem,LinearEquiv.coe_coe,map_zero]
  have wPrim : DB.mulVecLin wB=0 := by
    have wk : wB∈(prefixPrimitive P.primitiveMatrix P.W b).ker :=
      P.anchored_prefix_primitive_of_invisible origin top tri (a0.trans_le ab) bl w hw invisible
    change ((LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b)).toMatrix') *ᵥ wB=0
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,
      LinearMap.mem_ker.mp wk,LinearEquiv.coe_coe,map_zero]
  let κB := Fin (finrank K ((I → K) ⧸ prefixErrors P.W b))
  have dY : DB.map τ*Y=0 := by
    change DB.map τ*vecMulVec (τ ∘ wB) l=0
    rw [constant_mul_outer,wPrim]
    ext i j
    simp only [Matrix.vecMulVec_apply,Function.comp_apply,Pi.zero_apply,map_zero,zero_mul,Matrix.zero_apply]
  have subS : SH V=SH U-SH Y := by
    change (U-Y).map σ*G=U.map σ*G-Y.map σ*G
    have e : (U-Y).map σ=U.map σ-Y.map σ := Matrix.ext (fun i j => map_sub σ (U i j) (Y i j))
    rw [e,Matrix.sub_mul]
  have qSY : QB.map τ*SH Y=0 := by
    have yshift : Y.map σ=vecMulVec (τ ∘ wB) (σ ∘ l) := by
      ext i j
      change σ (τ (wB i)*l j)=τ (wB i)*σ (l j)
      rw [map_mul,AlgEquiv.commutes]
    change QB.map τ*(Y.map σ*G)=0
    rw [yshift,← Matrix.mul_assoc,constant_mul_outer,wCol]
    have z : (vecMulVec (τ ∘ (0 : κB → K)) (σ ∘ l))=0 := by
      ext i j
      simp only [Matrix.vecMulVec_apply,Function.comp_apply,Pi.zero_apply,map_zero,zero_mul,Matrix.zero_apply]
    change vecMulVec (τ ∘ (0 : κB → K)) (σ ∘ l)*G=0
    rw [z,Matrix.zero_mul]
  have qSV : QB.map τ*SH V=QB.map τ*SH U := by
    rw [subS,Matrix.mul_sub,qSY,sub_zero]
  have xW : CX.mulVecLin wB=wXB+δB := by
    funext i
    change (CX *ᵥ wB) i= wXB i+δB i
    rw [Matrix.mulVec_diagonal]
    change P.x i.val*w i.val=wX i.val+(P.x i.val*w i.val-wX i.val)
    ring
  let Delta := vecMulVec (τ ∘ δB) l
  have qX : QB.map τ*(CX.map τ*Y)=QB.map τ*Delta := by
    change QB.map τ*(CX.map τ*vecMulVec (τ ∘ wB) l)=QB.map τ*Delta
    rw [constant_mul_outer,xW]
    have e : vecMulVec (τ ∘ (wXB+δB)) l=vecMulVec (τ ∘ wXB) l+Delta := by
      ext i j
      change τ (wXB i+δB i)*l j=τ (wXB i)*l j+τ (δB i)*l j
      rw [map_add,add_mul]
    rw [e,Matrix.mul_add,constant_mul_outer,wXCol]
    have z : (vecMulVec (τ ∘ (0 : κB → K)) l)=0 := by
      ext i j
      simp only [Matrix.vecMulVec_apply,Function.comp_apply,Pi.zero_apply,map_zero,zero_mul,Matrix.zero_apply]
    change vecMulVec (τ ∘ (0 : κB → K)) l+QB.map τ*Delta=QB.map τ*Delta
    rw [z,zero_add]
  let ErrP := M.map τ*V-s • SH V
  let ErrX := SH V-CX.map τ*V-Delta
  have qErrP : QB.map τ*ErrP=0 := by
    change QB.map τ*(M.map τ*V-s • SH V)=0
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.map_mul,qbPrim,Matrix.mul_smul,qSV,
      show V=U-Y from rfl,Matrix.mul_sub,dY,sub_zero]
    apply sub_eq_zero.mpr
    rw [show QB.map τ*SH U=TB.map τ*U by simpa only [SH,← Matrix.mul_assoc] using tr,
      pen,smul_smul,inv_mul_cancel₀ RatFunc.X_ne_zero,one_smul]
  have qErrX : QB.map τ*ErrX=0 := by
    change QB.map τ*(SH V-CX.map τ*(U-Y)-Delta)=0
    rw [Matrix.mul_sub,Matrix.mul_sub,qSV,Matrix.mul_sub,Matrix.mul_sub,qX]
    have eq : QB.map τ*SH U=QB.map τ*(CX.map τ*U) := by
      rw [← Matrix.mul_assoc (QB.map τ) (CX.map τ) U,← Matrix.map_mul,qbClk]
      simpa only [SH,← Matrix.mul_assoc] using tr
    rw [eq]
    abel
  let H := V.submatrix h id
  let Kb := V.submatrix f id
  let Sₐ := H.map σ*G
  let Sj := Kb.map σ*G
  have regV := (regularMatrix_sub_jets U Y regU (regularMatrix_const_outer_jets wB l regl).1).1
  have zeroP : H p=0 := by
    funext j
    change U (h p) j-τ (w p.val)*(τ ((w p.val)⁻¹)*U (h p) j)=0
    rw [← mul_assoc,← map_mul, mul_inv_cancel₀ hp,map_one,one_mul,sub_self]
  have ep := physicalPrefix_rational_error_matrix_split P.primitiveMatrix tri P.x P.W ab a0 LA LB E exactOn ErrP qErrP
  have ex := physicalPrefix_rational_error_matrix_split P.primitiveMatrix tri P.x P.W ab a0 LA LB E exactOn ErrX qErrX
  have headP : (M.map τ*V).submatrix h id=A₁.map τ*H := by
    ext i j
    have eq := physicalPrefix_mulVec_head ab a0 (M.map τ)
      (fun i k lt => by change τ (P.B i.val k.val)=0; rw [tri _ _ lt,map_zero]) (fun k => V k j)
    exact congrFun eq i
  have blockP : (M.map τ*V).submatrix f id=A₀.map τ*H+L.map τ*Kb := by
    ext i j
    exact congrFun (physicalPrefix_mulVec_split ab a0 (M.map τ) (fun k => V k j)) (f i)
  have headX : (CX.map τ*V).submatrix h id=Cₐ.map τ*H := by
    ext i j
    change (CX.map τ*V) (h i) j=(Cₐ.map τ*H) i j
    rw [constant_diag_mul,constant_diag_mul]
    rfl
  have blockX : (CX.map τ*V).submatrix f id=C.map τ*Kb := by
    ext i j
    change (CX.map τ*V) (f i) j=(C.map τ*Kb) i j
    rw [constant_diag_mul,constant_diag_mul]
    rfl
  have hs : (SH V).submatrix h id=Sₐ := by ext i j; rfl
  have js : (SH V).submatrix f id=Sj := by ext i j; rfl
  have δA : Delta.submatrix h id=0 := by
    ext i j
    change τ (P.x i.val*w i.val-wX i.val)*l j=0
    rw [clockLift,sub_self,map_zero,zero_mul]
  have δJ : Delta.submatrix f id=vecMulVec (τ ∘ δ) l := rfl
  have paEq : ErrP.submatrix h id=A₁.map τ*H-s • Sₐ := by
    change (M.map τ*V).submatrix h id-s • (SH V).submatrix h id=_
    rw [headP,hs]
  have pjEq : ErrP.submatrix f id=A₀.map τ*H+L.map τ*Kb-s • Sj := by
    change (M.map τ*V).submatrix f id-s • (SH V).submatrix f id=_
    rw [blockP,js]
  have xaEq : ErrX.submatrix h id=Sₐ-Cₐ.map τ*H := by
    change (SH V).submatrix h id-(CX.map τ*V).submatrix h id-Delta.submatrix h id=_
    rw [hs,headX,δA,sub_zero]
  have xjEq : ErrX.submatrix f id=Sj-C.map τ*Kb-vecMulVec (τ ∘ δ) l := by
    change (SH V).submatrix f id-(CX.map τ*V).submatrix f id-Delta.submatrix f id=_
    rw [js,blockX,δJ]
  have headEq : DA.map τ*H=s • (QA.map τ*Sₐ) := by
    have eq := ep.1
    rw [paEq,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.map_mul,qaPrim,Matrix.mul_smul] at eq
    exact sub_eq_zero.mp eq
  have blockEq : L.map τ*Kb+Cpl.map τ*H=s • (Sj-F.map τ*Sₐ) := by
    have eq := ep.2
    rw [pjEq,paEq,Matrix.mul_sub,Matrix.mul_smul] at eq
    have cpMap : Cpl.map τ=A₀.map τ-F.map τ*A₁.map τ := by
      rw [← Matrix.map_mul]
      exact Matrix.ext (fun i j => map_sub τ (A₀ i j) ((F*A₁) i j))
    rw [cpMap,Matrix.sub_mul,Matrix.mul_assoc,smul_sub]
    calc
      _ = (A₀.map τ*H+L.map τ*Kb-s • Sj) +
        (s • Sj-F.map τ*(A₁.map τ*H)) := by abel
      _ = _ := by rw [eq]; abel
  have clockEq : Sj-C.map τ*Kb=F.map τ*(Sₐ-Cₐ.map τ*H)+vecMulVec (τ ∘ δ) l := by
    have eq := ex.2
    rw [xjEq,xaEq] at eq
    exact (sub_eq_iff_eq_add).mp eq
  have dz : δ=0 := rational_early_pivot_cancel QA DA L C Cₐ Cpl F G H Kb p δ l regG
    (fun i j => regV (h i) j) (fun i j => regV (f i) j) regl nil commute detect unit kill livel zeroP
    headEq blockEq clockEq
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases ia : i.val<a
    · exact sub_eq_zero.mp (headZero i ia)
    · let j : J := ⟨i,Nat.le_of_not_gt ia,hi⟩
      exact sub_eq_zero.mp (congrFun dz j)
  · intro rationalUnit guard
    change (infinityResidue ∘ l≠0) ∧ V=0
    have zeroDelta : vecMulVec (τ ∘ δ) l=0 := by
      ext i j
      simp only [dz,Matrix.vecMulVec_apply,Function.comp_apply,Pi.zero_apply,map_zero,zero_mul,Matrix.zero_apply]
    rw [zeroDelta,add_zero] at clockEq
    have obs : QA.map τ*Sₐ=(QA*Cₐ).map τ*H := by
      have eq := ex.1
      change QA.map τ*ErrX.submatrix h id=0 at eq
      rw [xaEq,Matrix.mul_sub,← Matrix.mul_assoc (QA.map τ) (Cₐ.map τ) H,← Matrix.map_mul] at eq
      exact sub_eq_zero.mp eq
    have peq : (QA*Cₐ).map τ*H=(RatFunc.X+τ 0) • (DA.map τ*H) := by
      rw [map_zero,add_zero,headEq,smul_smul,mul_inv_cancel₀ RatFunc.X_ne_zero,one_smul,obs]
    have ph := (rationalPencil_columns_iff_matrix (QA*Cₐ) DA 0 H).mpr peq
    obtain ⟨hg,kg⟩ := rational_regular_full_block_collapse_on_pivot (QA*Cₐ) DA Cₐ L xJ Cpl F G H Kb
      p zeroP rationalUnit regG (fun i j => regV (f i) j) nil commute detect ph
      (fun i => guard (f i)) blockEq clockEq
    refine ⟨livel,?_⟩
    ext i j
    obtain ⟨k,rfl⟩ := (physicalPrefixSplit ab a0).surjective i
    rcases k with k | k
    · exact congrArg (fun M : Matrix A β (RatFunc K) => M k j) hg
    · exact congrArg (fun M : Matrix J β (RatFunc K) => M k j) kg

private theorem ResidualBand.early_pivot_cancellation_on_regular_prefix_at_terminal_cut
    {β : Type*} [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g)
    (a b : ℕ) (ab : a≤b)
    (w wX : Fin (d+1) → K) (hw : w∈P.W) (hwX : wX∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=g*g+5*g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    (∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) →
    let I := PhysicalPrefix (d+1) b
    ∀ (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let LB := (Module.finBasis K ((I → K) ⧸ prefixErrors P.W b)).equivFun
    let QB := (LB.toLinearMap.comp (prefixErrors P.W b).mkQ).toMatrix'
    let DB := (LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b)).toMatrix'
    let TB := (LB.toLinearMap.comp (prefixClock P.x P.W b)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i j, (U i j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (TB.map τ)*U=(RatFunc.X : RatFunc K) • (DB.map τ*U) →
    (QB.map τ)*U.map (parameterShift (1:K))*G=TB.map τ*U →
    IsUnit (G.map infinityResidue) →
    (infinityResidue ∘ U (physicalPrefixInclusion ab p))≠0 →
    let h := physicalPrefixInclusion (n := d+1) ab
    let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*U (h p) j
    let V := U-vecMulVec (τ ∘ (fun i : I => w i.val)) l
    (∀ i : Fin (d+1), i.val<b → P.x i*w i=wX i) ∧
    (IsUnit G →
      (∀ (i : I) (q : ℤ), q≤0 →
        (∀ j, V i j=0 ∨ (V i j).intDegree≤q) →
        (∃ j, V i j≠0 ∧ (V i j).intDegree=q) →
        (∀ j, rationalGrowthBelow
          (rationalRowShift G (V i) j-RatFunc.C (P.x i.val)*V i j) (q-1)) → False) →
      (infinityResidue ∘ l≠0) ∧ V=0) := by
  classical
  intro T₀ C₀ e ha hb short cut rankA rankB invisible hp clockLift I U G LB QB DB TB τ
    regU regG pen tr unit live
  have a0 : 0<a := by rw [ha]; exact Nat.succ_pos _
  have bl : b≤d+1 := hb ▸ rowEnd_le _
  have equal := rankA.trans rankB.symm
  let J := PhysicalInterval (d+1) a b
  let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  obtain ⟨_,flat,kernel,image,dim,clock⟩ :=
    P.first_deficient_preceding_row_image_of_equal_errors_at_terminal_cut origin top tri large a b
      ha hb short cut equal
  obtain ⟨full,dimB,comm⟩ := full_block_columns B (fun j => P.x j.val)
    ⟨kernel.trans image.symm,kernel ▸ dim,clock⟩
  have liveA : (fun i : PhysicalPrefix (d+1) a => w i.val)≠0 :=
    fun z => hp (congrFun z p)
  have line := P.preceding_primitive_head_line_of_full_block origin top tri large a0 ab bl w hw
    rankB invisible dimB liveA
  exact P.early_pivot_cancellation_on_paid_regular_prefix origin top tri a0 ab bl w wX hw hwX p
    flat image full comm line equal invisible hp clockLift U G regU regG pen tr unit live

private theorem ResidualBand.early_pivot_cancellation_on_regular_prefix
    {β : Type*} [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b)
    (w wX : Fin (d+1) → K) (hw : w∈P.W) (hwX : wX∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    (∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) →
    let I := PhysicalPrefix (d+1) b
    ∀ (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let LB := (Module.finBasis K ((I → K) ⧸ prefixErrors P.W b)).equivFun
    let QB := (LB.toLinearMap.comp (prefixErrors P.W b).mkQ).toMatrix'
    let DB := (LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b)).toMatrix'
    let TB := (LB.toLinearMap.comp (prefixClock P.x P.W b)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i j, (U i j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (TB.map τ)*U=(RatFunc.X : RatFunc K) • (DB.map τ*U) →
    (QB.map τ)*U.map (parameterShift (1:K))*G=TB.map τ*U →
    IsUnit (G.map infinityResidue) →
    (infinityResidue ∘ U (physicalPrefixInclusion ab p))≠0 →
    let h := physicalPrefixInclusion (n := d+1) ab
    let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*U (h p) j
    let V := U-vecMulVec (τ ∘ (fun i : I => w i.val)) l
    (∀ i : Fin (d+1), i.val<b → P.x i*w i=wX i) ∧
    (IsUnit G →
      (∀ (i : I) (q : ℤ), q≤0 →
        (∀ j, V i j=0 ∨ (V i j).intDegree≤q) →
        (∃ j, V i j≠0 ∧ (V i j).intDegree=q) →
        (∀ j, rationalGrowthBelow
          (rationalRowShift G (V i) j-RatFunc.C (P.x i.val)*V i j) (q-1)) → False) →
      (infinityResidue ∘ l≠0) ∧ V=0) := by
  intro T₀ C₀ e ha hb short
  have cut := (P.first_deficient_block tri origin top (by omega : 2≤g) near short).2.2.1
  exact P.early_pivot_cancellation_on_regular_prefix_at_terminal_cut origin top tri (by omega : 2≤g)
    a b ab w wX hw hwX p ha hb short cut

/-- For the actual first-jet terminal transfer, the same live early
pivot used on the two preceding full-visible prefixes has no clock
correction at the later prefix. The full clock-multiplied error lifts
inside the actual error space before pivot deletion. -/
theorem ResidualBand.first_deficient_early_pivot_clock_descends
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K))*G=
      T.map (algebraMap K (RatFunc K))*U →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    (∃ wX∈P.W, ∀ i : Fin (d+1), i.val<b → P.x i*w i=wX i) ∧
    let B := PhysicalPrefix (d+1) b
    let wB : B → K := fun i => w i.val
    let π := deleteAlong wB (physicalPrefixInclusion ab p)
    let W' := (prefixErrors P.W b).map π
    W'.mkQ (π (fun i : B => P.x i.val*w i.val))=0 := by
  classical
  intro T₀ C₀ e h c hc I x ha hb short rankA rankB invis wp L U G Q D T regHead regG pen tr
    shift prim cap V₂ G₀ G₁ inj unit law matching
  obtain ⟨⟨wX,hwX,lift⟩, ac,live⟩ :=
    P.first_deficient_early_head_clock_lift origin top tri large near a b ab w hw p
      ha hb short rankA rankB invis wp L U G regHead regG pen tr shift prim cap inj law matching
  have ehead := (P.first_deficient_block tri origin top (by omega : 2≤g) near short).2.1
  change e g+1=h at ehead
  have bh : b≤h := by
    rw [hb,← ehead]
    exact (rowEnd_mono (T := T₀) (Y := C₀ ⊓ annih P.W) (Nat.sub_le g 1)).trans (Nat.le_succ _)
  let bc := bh.trans hc
  let B := PhysicalPrefix (d+1) b
  let iB := physicalPrefixInclusion (n := d+1) bc
  let LB := (Module.finBasis K ((B → K) ⧸ prefixErrors P.W b)).equivFun
  let τ := algebraMap K (RatFunc K)
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have step := physicalPrefix_rational_matrix_transfer_restrict P.primitiveMatrix tri P.x P.W bc LB L
    U G penCol tr
  let UB := U.submatrix iB id
  have regUB (i : B) (j : β) : (UB i j).intDegree≤0 :=
    regHead (physicalPrefixInclusion bh i) j
  have same : regularTransferLeading G=G.map infinityResidue := Matrix.ext (regularTransferLeading_apply G)
  have unitB : IsUnit (G.map infinityResidue) := same ▸ (show IsUnit (regularTransferLeading G) from unit)
  have liveB : (infinityResidue ∘ UB (physicalPrefixInclusion ab p))≠0 := live
  have all := (P.early_pivot_cancellation_on_regular_prefix origin top tri large near a b ab
    w wX hw hwX p ha hb short rankA rankB invis wp lift UB G regUB regG step.1 step.2 unitB liveB).1
  refine ⟨⟨wX,hwX,all⟩,?_⟩
  intro B' wB π W'
  have eq : (fun i : B' => P.x i.val*w i.val)=(fun i : B' => wX i.val) :=
    funext fun i => all i.val i.property.2
  rw [eq]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem ⟨wX,hwX,rfl⟩)

/-- A full paid preceding block with both error ranks visible
collapses in the literal early-pivot chart. The same terminal
clock witness supplies its head lift and the signed obstruction. -/
theorem ResidualBand.early_pivot_regular_block_collapses_of_paid_rows
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g a b h c bound : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a0 : 0<a) (ab : a≤b) (bh : b≤h) (hc : h≤c) (bl : b≤d+1)
    (grade : ∀ k : ℤ, -(↑bound : ℤ)≤k → k≤0 → (k:K)-2≠0)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    finrank K P.W=g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    (let J := PhysicalInterval (d+1) a b
     let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
     let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
     let y : J → K := fun j => P.x j.val
     let Y₀ := (rowGraph T₀ 0 b ⊔ rowPrefix K (d+1) a).map ρ
     a≤b ∧ rowGraph T₀ 0 b≤rowGraph T₀ 0 a ⊔ Y ∧ B.vecMulLinear.ker=Y₀ ∧
       LinearMap.range B.vecMulLinear=Y₀ ∧ finrank K Y₀=g-1 ∧
       ∀ v, B.vecMulLinear (y*v)=y*B.vecMulLinear v) →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    IsUnit G →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ * U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ (u : I → K) (j : β), ((τ ∘ u) ᵥ* U) j≠0 →
      -(↑bound : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) →
    (∃ (ξ : K) (z : β → K), regularTransferLeading G *ᵥ z=ξ • z ∧
      let eC : I → K := fun i =>
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
      eC∈prefixErrors P.W c ∧ eC≠0) →
    let V₂ := properQuadraticLeading x U
    let V₁ := properQuadraticFirstJet x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) →
    ∃ bc : b≤c,
      let B := PhysicalPrefix (d+1) b
      let u : B → K := fun i => w i.val
      let UB := U.submatrix (physicalPrefixInclusion bc) id
      let l : β → RatFunc K := fun j =>
        τ ((w p.val)⁻¹)*UB (physicalPrefixInclusion ab p) j
      (infinityResidue ∘ l≠0) ∧ UB=vecMulVec (τ ∘ u) l := by
  classical
  intro T₀ C₀ Y I x rankW rankA rankB invis wp rowData L U G Q D T τ regHead regG
    rationalUnit pen tr lower witness V₂ V₁ G₀ G₁ inj unit law jet
  let J := PhysicalInterval (d+1) a b
  let B₀ : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  obtain ⟨_,flat,kernel,image,dim,clock⟩ := rowData
  obtain ⟨full,dimB,comm⟩ := full_block_columns B₀ (fun j => P.x j.val)
    ⟨kernel.trans image.symm,kernel ▸ dim,clock⟩
  have equal := rankA.trans rankB.symm
  have liveA : (fun i : PhysicalPrefix (d+1) a => w i.val)≠0 :=
    fun z => wp (congrFun z p)
  have line := P.preceding_primitive_head_line_of_full_block origin top tri large a0 ab bl w hw
    rankB invis dimB liveA
  obtain ⟨⟨wX,hwX,lift⟩,ac,live⟩ := P.early_head_clock_lift_of_kernel_line tri ab bh hc
    w hw p rankW rankA wp line L U G regHead regG pen witness
  let bc := bh.trans hc
  let B := PhysicalPrefix (d+1) b
  let iB := physicalPrefixInclusion (n := d+1) bc
  let pB := physicalPrefixInclusion (n := d+1) ab p
  let LB := (Module.finBasis K ((B → K) ⧸ prefixErrors P.W b)).equivFun
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have step := physicalPrefix_rational_matrix_transfer_restrict P.primitiveMatrix tri P.x P.W bc LB L
    U G penCol tr
  let UB := U.submatrix iB id
  let u : B → K := fun i => w i.val
  let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UB pB j
  let V := UB-vecMulVec (τ ∘ u) l
  have regUB (i : B) (j : β) : (UB i j).intDegree≤0 :=
    regHead (physicalPrefixInclusion bh i) j
  have same : regularTransferLeading G=G.map infinityResidue := Matrix.ext (regularTransferLeading_apply G)
  have unitB : IsUnit (G.map infinityResidue) := same ▸ (show IsUnit (regularTransferLeading G) from unit)
  have liveB : (infinityResidue ∘ UB pB)≠0 := live
  have collapse := (P.early_pivot_cancellation_on_paid_regular_prefix origin top tri a0 ab bl
    w wX hw hwX p flat image full comm line equal invis wp lift UB G regUB regG
      step.1 step.2 unitB liveB).2
  have guard (i : B) (k : ℤ) (nonpos : k≤0) (rowCap : ∀ j, V i j=0 ∨ (V i j).intDegree≤k)
      (peak : ∃ j, V i j≠0 ∧ (V i j).intDegree=k)
      (tiny : ∀ j, rationalGrowthBelow
        (rationalRowShift G (V i) j-RatFunc.C (P.x i.val)*V i j) (k-1)) : False := by
    obtain ⟨j,nz,deg⟩ := peak
    let coeff : I → K := Pi.single (iB i) 1-(u i*(u pB)⁻¹) • Pi.single (iB pB) 1
    have rowEq : (τ ∘ coeff) ᵥ* U=V i := pivot_subtracted_row_is_constant_read U iB u pB i
    have low := lower coeff j (by rwa [rowEq])
    rw [rowEq,deg] at low
    have guard := grade k low nonpos
    exact rational_clock_no_two_lower_grades _ _ _ G regG (P.x i.val) (V i) k rowCap
      ⟨j,nz,deg⟩ tiny guard inj unit law jet
  obtain ⟨nl,z⟩ := collapse rationalUnit guard
  exact ⟨bc,nl,sub_eq_zero.mp z⟩

/-- At the actual unchanged terminal cut, the early-deleted
preceding state collapses to the selected live error line. The
terminal witness and the paid grade are those of the same U and G. -/
theorem ResidualBand.first_deficient_early_pivot_regular_block_collapses_at_terminal_cut
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g)
    (grade : ∀ k : ℤ, -(↑(2*g*g+5*g-2) : ℤ)≤k → k≤0 → (k:K)-2≠0)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    IsUnit G →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ * U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ (u : I → K) (j : β), ((τ ∘ u) ᵥ* U) j≠0 →
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) →
    (∃ (ξ : K) (z : β → K), regularTransferLeading G *ᵥ z=ξ • z ∧
      let eC : I → K := fun i =>
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
      eC∈prefixErrors P.W c ∧ eC≠0) →
    let V₂ := properQuadraticLeading x U
    let V₁ := properQuadraticFirstJet x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) →
    ∃ bc : b≤c,
      let B := PhysicalPrefix (d+1) b
      let u : B → K := fun i => w i.val
      let UB := U.submatrix (physicalPrefixInclusion bc) id
      let l : β → RatFunc K := fun j =>
        τ ((w p.val)⁻¹)*UB (physicalPrefixInclusion ab p) j
      (infinityResidue ∘ l≠0) ∧ UB=vecMulVec (τ ∘ u) l := by
  classical
  intro T₀ C₀ e h c hc I x ha hb short cut rankA rankB invis wp L U G Q D T τ regHead regG
    rationalUnit pen tr lower witness V₂ V₁ G₀ G₁ inj unit law jet
  have paid := P.first_deficient_terminal_rank_of_cut tri origin top cut
  have ehead := (P.first_deficient_block_of_terminal_rank tri origin top large short paid).2.1
  change e g+1=h at ehead
  have bh : b≤h := by
    rw [hb,← ehead]
    exact (rowEnd_mono (T := T₀) (Y := C₀ ⊓ annih P.W) (Nat.sub_le g 1)).trans (Nat.le_succ _)
  have a0 : 0<a := by rw [ha]; exact Nat.succ_pos _
  have bl : b≤d+1 := hb ▸ rowEnd_le _
  have rankW := (P.first_deficient_block_of_terminal_rank tri origin top large short paid).1
  have rowData := P.first_deficient_preceding_row_image_of_equal_errors_at_terminal_cut
    origin top tri large a b ha hb short cut (rankA.trans rankB.symm)
  exact P.early_pivot_regular_block_collapses_of_paid_rows origin top tri large a0 ab bh hc bl grade
    w hw p rankW rankA rankB invis wp rowData L U G regHead regG rationalUnit pen tr lower
    witness inj unit law jet

/-- The actual early-pivot allocation u=v=g collapses to the
invisible line on the entire preceding prefix. The line coefficient
is the literal removed pivot divided by its nonzero error value.
It has nonzero constant residue. This uses the same U and G and the
explicit extra d+1 unit of the terminal two-grade prohibition. -/
theorem ResidualBand.first_deficient_early_pivot_regular_block_collapses_of_two
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    IsUnit G →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ * U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ (u : I → K) (j : β), ((τ ∘ u) ᵥ* U) j≠0 →
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let V₁ := properQuadraticFirstJet x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) →
    ∃ bc : b≤c,
      let B := PhysicalPrefix (d+1) b
      let u : B → K := fun i => w i.val
      let UB := U.submatrix (physicalPrefixInclusion bc) id
      let l : β → RatFunc K := fun j =>
        τ ((w p.val)⁻¹)*UB (physicalPrefixInclusion ab p) j
      (infinityResidue ∘ l≠0) ∧ UB=vecMulVec (τ ∘ u) l := by
  intro T₀ C₀ e h c hc I x ha hb short rankA rankB invis wp L U G Q D T τ regHead regG
    rationalUnit pen tr lower shift prim cap V₂ V₁ G₀ G₁ inj unit law jet
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  have matching := proper_clock_first_jet_matching (fun i : {i : I // x i≠0} => x i.val) V₂ V₁ G₀ G₁ jet
  obtain ⟨ξ,z,_,eig,err,live⟩ :=
    P.first_deficient_terminal_clock_error_witness_of_two origin top tri large near short L U G
      regHead regG tr shift prim cap inj law matching
  have nd : d+1=2*g*g+5*g :=
    ((P.anchored_rows (e := 0) tri origin top).first_deficient large near short).1
  have posD : 0<d := by
    have prod : 0<g*g := Nat.mul_pos (by omega) (by omega)
    omega
  have pred : 2*g*g+5*g-2=d-1 := by omega
  have grade (k : ℤ) (lo : -(↑(2*g*g+5*g-2) : ℤ)≤k) (hi : k≤0) : (k:K)-2≠0 := by
    rw [pred] at lo
    exact degree_two_guard posD units endUnit lo hi
  exact P.first_deficient_early_pivot_regular_block_collapses_at_terminal_cut origin top tri large grade
    a b ab w hw p ha hb short cut rankA rankB invis wp L U G regHead regG rationalUnit pen tr lower
    ⟨ξ,z,eig,err,live⟩ inj unit law jet

theorem ResidualBand.first_deficient_early_pivot_regular_block_collapses
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    IsUnit G →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ * U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ (u : I → K) (j : β), ((τ ∘ u) ᵥ* U) j≠0 →
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let V₁ := properQuadraticFirstJet x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) →
    ∃ bc : b≤c,
      let B := PhysicalPrefix (d+1) b
      let u : B → K := fun i => w i.val
      let UB := U.submatrix (physicalPrefixInclusion bc) id
      let l : β → RatFunc K := fun j =>
        τ ((w p.val)⁻¹)*UB (physicalPrefixInclusion ab p) j
      (infinityResidue ∘ l≠0) ∧ UB=vecMulVec (τ ∘ u) l := by
  exact P.first_deficient_early_pivot_regular_block_collapses_of_two origin top tri (by omega : 2≤g) near units endUnit a b ab w hw p

end RKResearch.Certified.Graded.Chronological
