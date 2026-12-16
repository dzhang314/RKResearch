module

public import RKCert.ReviewedNative.Chronological.AnchoredEarlyHeadClockLift
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalGuardedDegree
public import RKCert.ReviewedNative.Chronological.AnchoredEarlyPivotCorrection
public import RKCert.ReviewedNative.Chronological.AnchoredEarlyPivotCoupling
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixProjection
public import RKCert.ReviewedNative.Chronological.RationalEarlyPivotCancellation
import RKCert.ReviewedNative.Chronological.RationalTransferRestriction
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

private theorem prefix_errors_disjoint_of_equal_finrank {n a b : ℕ}
    (W : Submodule K (Fin n → K)) (ab : a≤b)
    (rank : finrank K (prefixErrors W a)=finrank K (prefixErrors W b)) :
    Disjoint (prefixErrors W b) (physicalPrefixRestriction ab).ker := by
  let r := physicalPrefixRestriction (K := K) (n := n) ab
  have eq : (prefixErrors W b).map r=prefixErrors W a := by
    apply le_antisymm
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,rfl⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
  have sum := (r.domRestrict (prefixErrors W b)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,eq,rank] at sum
  have dim0 : finrank K (r.domRestrict (prefixErrors W b)).ker=0 :=
    Nat.add_left_cancel (sum.trans (Nat.add_zero (finrank K (prefixErrors W b))).symm)
  apply Submodule.disjoint_def.mpr
  intro w hw hwk
  let z : prefixErrors W b := ⟨w,hw⟩
  have kz : z∈(r.domRestrict (prefixErrors W b)).ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hwk)
  rw [Submodule.finrank_eq_zero.mp dim0] at kz
  exact congrArg Subtype.val ((Submodule.mem_bot _).mp kz)

private theorem physicalPrefix_rational_error_matrix_split
    {n a b : ℕ} {κ κ' β : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j=0)
    (x : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (a0 : 0<a)
    (LA : ((PhysicalPrefix n a → K) ⧸ prefixErrors W a) ≃ₗ[K] (κ → K))
    (LB : ((PhysicalPrefix n b → K) ⧸ prefixErrors W b) ≃ₗ[K] (κ' → K))
    (E : (PhysicalPrefix n a → K) →ₗ[K] (PhysicalPrefix n b → K))
    (exactOn : ∀ v∈prefixErrors W b, E (physicalPrefixRestriction ab v)=v)
    (err : Matrix (PhysicalPrefix n b) β (RatFunc K)) :
    let τ := algebraMap K (RatFunc K)
    let QA := (LA.toLinearMap.comp (prefixErrors W a).mkQ).toMatrix'
    let QB := (LB.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'
    let h := physicalPrefixInclusion (n := n) ab
    let f := physicalIntervalInclusion (n := n) (c := b) a0
    let F := E.toMatrix'.submatrix f id
    QB.map τ*err=0 →
      QA.map τ*err.submatrix h id=0 ∧ err.submatrix f id=F.map τ*err.submatrix h id := by
  classical
  intro τ QA QB h f F zero
  let R := (physicalPrefixRestriction (K := K) (n := n) ab).toMatrix'
  let Q := ((LA.toLinearMap.comp (prefixQuotientRestriction W ab)).comp LB.symm.toLinearMap).toMatrix'
  have eq : QA*R=Q*QB := (prefixReads_restrict_matrix M tri x W ab LB LA).1
  constructor
  · rw [← physicalPrefixRestriction_map_mul τ ab,← Matrix.mul_assoc,← Matrix.map_mul,eq,
      Matrix.map_mul,Matrix.mul_assoc,zero,Matrix.mul_zero]
  · ext i j
    let v := fun l => err l j
    have hz : rationalRead QB v=0 := by
      funext k
      exact congrArg (fun A : Matrix κ' β (RatFunc K) => A k j) zero
    have lift := physicalPrefix_rational_error_reconstruct W ab LB E exactOn v hz
    rw [physicalPrefixRestriction_rationalRead] at lift
    exact (congrFun lift (f i)).symm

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
  classical
  intro T₀ C₀ e ha hb short rankA rankB invisible hp clockLift I U G LB QB DB TB τ
    regU regG pen tr unit live
  let A := PhysicalPrefix (d+1) a
  let J := PhysicalInterval (d+1) a b
  have a0 : 0<a := by rw [ha]; exact Nat.succ_pos _
  have bl : b≤d+1 := hb ▸ rowEnd_le _
  let h := physicalPrefixInclusion (n := d+1) ab
  let f := physicalIntervalInclusion (n := d+1) (c := b) a0
  let LA := (Module.finBasis K ((A → K) ⧸ prefixErrors P.W a)).equivFun
  let QA := (LA.toLinearMap.comp (prefixErrors P.W a).mkQ).toMatrix'
  let DA := (LA.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W a)).toMatrix'
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_physicalPrefix_error_lift P.W ab
    (prefix_errors_disjoint_of_equal_finrank P.W ab (rankA.trans rankB.symm))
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
  obtain ⟨full,_,comm⟩ := P.first_deficient_preceding_full_of_equal_errors origin top tri large near a b
    ha hb short (rankA.trans rankB.symm)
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
    exact P.first_deficient_early_pivot_zero_coupling_detect origin top tri large near a b ab a0 w hw p
      ha hb short rankA rankB invisible hp E into sectionOn
  let wB : I → K := fun i => w i.val
  let wXB : I → K := fun i => wX i.val
  let δB : I → K := fun i => P.x i.val*w i.val-wX i.val
  let δ : J → K := δB ∘ f
  obtain ⟨headZero,kill⟩ := P.first_deficient_early_pivot_correction_kernel origin top tri large near
    a b w wX hw hwX ha hb short (rankA.trans rankB.symm) invisible clockLift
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
  let QB := (LB.toLinearMap.comp (prefixErrors P.W b).mkQ).toMatrix'
  let DB := (LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b)).toMatrix'
  let TB := (LB.toLinearMap.comp (prefixClock P.x P.W b)).toMatrix'
  let R := (physicalPrefixRestriction (K := K) (n := d+1) bc).toMatrix'
  let M := ((LB.toLinearMap.comp (prefixQuotientRestriction P.W bc)).comp L.symm.toLinearMap).toMatrix'
  let τ := algebraMap K (RatFunc K)
  obtain ⟨q,tb,tc⟩ : QB*R=M*Q ∧ DB*R=M*D ∧ TB*R=M*T :=
    prefixReads_restrict_matrix P.primitiveMatrix tri P.x P.W bc L LB
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have step := rationalTransfer_restrict Q T D QB TB DB R M q tc tb (1:K)
    (RatFunc.X : RatFunc K) U G penCol tr
  change TB.map τ*(R.map τ*U)=(RatFunc.X : RatFunc K) • (DB.map τ*(R.map τ*U)) ∧
    QB.map τ*(R.map τ*U).map (parameterShift (1:K))*G=TB.map τ*(R.map τ*U) at step
  rw [physicalPrefixRestriction_map_mul τ bc] at step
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

private theorem pivot_subtracted_row_is_constant_read
    {I J β : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I β (RatFunc K)) (f : J → I) (u : J → K)
    (p i : J) :
    let τ := algebraMap K (RatFunc K)
    let l : β → RatFunc K := fun j => τ ((u p)⁻¹)*U (f p) j
    let V := U.submatrix f id-vecMulVec (τ ∘ u) l
    let a : I → K := Pi.single (f i) 1-(u i*(u p)⁻¹) • Pi.single (f p) 1
    (τ ∘ a) ᵥ* U=V i := by
  classical
  intro τ l V a
  have axis (i : I) : τ ∘ (Pi.single i (1:K) : I → K)=(Pi.single i (1:RatFunc K) : I → RatFunc K) := by
    funext k
    by_cases h : k=i
    · rw [h,Function.comp_apply,Pi.single_eq_same,Pi.single_eq_same,map_one]
    · rw [Function.comp_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
  have eq : τ ∘ a=(Pi.single (f i) (1:RatFunc K) : I → RatFunc K)-
      τ (u i*(u p)⁻¹) • (Pi.single (f p) (1:RatFunc K) : I → RatFunc K) := by
    funext k
    change τ ((Pi.single (f i) (1:K) : I → K) k-
      (u i*(u p)⁻¹)*(Pi.single (f p) (1:K) : I → K) k)=_
    have ii : τ ((Pi.single (f i) (1:K) : I → K) k)=(Pi.single (f i) (1:RatFunc K) : I → RatFunc K) k :=
      congrFun (axis (f i)) k
    have pp : τ ((Pi.single (f p) (1:K) : I → K) k)=(Pi.single (f p) (1:RatFunc K) : I → RatFunc K) k :=
      congrFun (axis (f p)) k
    rw [map_sub,map_mul τ (u i*(u p)⁻¹),ii,pp]
    rfl
  rw [eq,sub_vecMul,smul_vecMul,Matrix.single_one_vecMul,Matrix.single_one_vecMul]
  funext j
  change U (f i) j-τ (u i*(u p)⁻¹)*U (f p) j=
    U (f i) j-τ (u i)*(τ ((u p)⁻¹)*U (f p) j)
  rw [map_mul,mul_assoc]

/-- The actual early-pivot allocation u=v=g collapses to the
invisible line on the entire preceding prefix. The line coefficient
is the literal removed pivot divided by its nonzero error value.
It has nonzero constant residue. This uses the same U and G and the
explicit extra d+1 unit of the terminal two-grade prohibition. -/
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
  classical
  intro T₀ C₀ e h c hc I x ha hb short rankA rankB invis wp L U G Q D T τ regHead regG
    rationalUnit pen tr lower shift prim cap V₂ V₁ G₀ G₁ inj unit law jet
  have matching := proper_clock_first_jet_matching (fun i : {i : I // x i≠0} => x i.val) V₂ V₁ G₀ G₁ jet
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
  let pB := physicalPrefixInclusion (n := d+1) ab p
  let LB := (Module.finBasis K ((B → K) ⧸ prefixErrors P.W b)).equivFun
  let QB := (LB.toLinearMap.comp (prefixErrors P.W b).mkQ).toMatrix'
  let DB := (LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b)).toMatrix'
  let TB := (LB.toLinearMap.comp (prefixClock P.x P.W b)).toMatrix'
  let R := (physicalPrefixRestriction (K := K) (n := d+1) bc).toMatrix'
  let M := ((LB.toLinearMap.comp (prefixQuotientRestriction P.W bc)).comp L.symm.toLinearMap).toMatrix'
  obtain ⟨q,tb,tc⟩ : QB*R=M*Q ∧ DB*R=M*D ∧ TB*R=M*T :=
    prefixReads_restrict_matrix P.primitiveMatrix tri P.x P.W bc L LB
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have step := rationalTransfer_restrict Q T D QB TB DB R M q tc tb (1:K)
    (RatFunc.X : RatFunc K) U G penCol tr
  change TB.map τ*(R.map τ*U)=(RatFunc.X : RatFunc K) • (DB.map τ*(R.map τ*U)) ∧
    QB.map τ*(R.map τ*U).map (parameterShift (1:K))*G=TB.map τ*(R.map τ*U) at step
  rw [physicalPrefixRestriction_map_mul τ bc] at step
  let UB := U.submatrix iB id
  let u : B → K := fun i => w i.val
  let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UB pB j
  let V := UB-vecMulVec (τ ∘ u) l
  have regUB (i : B) (j : β) : (UB i j).intDegree≤0 :=
    regHead (physicalPrefixInclusion bh i) j
  have same : regularTransferLeading G=G.map infinityResidue := Matrix.ext (regularTransferLeading_apply G)
  have unitB : IsUnit (G.map infinityResidue) := same ▸ (show IsUnit (regularTransferLeading G) from unit)
  have liveB : (infinityResidue ∘ UB pB)≠0 := live
  have collapse := (P.early_pivot_cancellation_on_regular_prefix origin top tri large near a b ab
    w wX hw hwX p ha hb short rankA rankB invis wp lift UB G regUB regG step.1 step.2 unitB liveB).2
  have nd : d+1=2*g*g+5*g :=
    ((P.anchored_rows (e := 0) tri origin top).first_deficient (by omega : 2≤g) near short).1
  have posD : 0<d := by
    have prod : 0<g*g := Nat.mul_pos (by omega) (by omega)
    omega
  have pred : 2*g*g+5*g-2=d-1 := by omega
  have guard (i : B) (k : ℤ) (nonpos : k≤0) (rowCap : ∀ j, V i j=0 ∨ (V i j).intDegree≤k)
      (peak : ∃ j, V i j≠0 ∧ (V i j).intDegree=k)
      (tiny : ∀ j, rationalGrowthBelow
        (rationalRowShift G (V i) j-RatFunc.C (P.x i.val)*V i j) (k-1)) : False := by
    obtain ⟨j,nz,deg⟩ := peak
    let coeff : I → K := Pi.single (iB i) 1-(u i*(u pB)⁻¹) • Pi.single (iB pB) 1
    have rowEq : (τ ∘ coeff) ᵥ* U=V i := pivot_subtracted_row_is_constant_read U iB u pB i
    have low := lower coeff j (by rwa [rowEq])
    rw [rowEq,deg,pred] at low
    have guard := degree_two_guard posD units endUnit low nonpos
    exact rational_clock_no_two_lower_grades _ _ _ G regG (P.x i.val) (V i) k rowCap
      ⟨j,nz,deg⟩ tiny guard inj unit law jet
  obtain ⟨nl,z⟩ := collapse rationalUnit guard
  exact ⟨bc,nl,sub_eq_zero.mp z⟩

end RKResearch.Certified.Graded.Chronological
