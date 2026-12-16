module

public import RKCert.ReviewedNative.Chronological.AnchoredLatePivotKernelSupport
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalGuardedDegree
import RKCert.ReviewedNative.Chronological.AnchoredRegularPrefixErrors
import RKCert.ReviewedNative.Chronological.AnchoredPrefixProjectedTransfer
import RKCert.ReviewedNative.Chronological.RationalSignedBlockCollapse
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

public section

/-! # Signed collapse on the actual late-pivot retained prefix -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

variable {K : Type*} [Field K]

set_option maxHeartbeats 1300000

private theorem literal_partition_matrix_reads
    {I A J β : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J]
    (h : A → I) (f : J → I)
    (B : (I → K) →ₗ[K] (I → K)) (B₁ : (A → K) →ₗ[K] (A → K))
    (B₀ : (A → K) →ₗ[K] (J → K)) (L : (J → K) →ₗ[K] (J → K))
    (hd : ∀ v, B v ∘ h=B₁ (v ∘ h))
    (jd : ∀ v, B v ∘ f=B₀ (v ∘ h)+L (v ∘ f))
    (V : Matrix I β (RatFunc K)) :
    let τ := algebraMap K (RatFunc K)
    ((B.toMatrix'.map τ)*V).submatrix h id=B₁.toMatrix'.map τ*V.submatrix h id ∧
    ((B.toMatrix'.map τ)*V).submatrix f id=
      B₀.toMatrix'.map τ*V.submatrix h id+L.toMatrix'.map τ*V.submatrix f id := by
  intro τ
  let Rh := LinearMap.funLeft K K h
  let Rj := LinearMap.funLeft K K f
  have eh : Rh.toMatrix'*B.toMatrix'=B₁.toMatrix'*Rh.toMatrix' := by
    rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext hd)
  have ej : Rj.toMatrix'*B.toMatrix'=B₀.toMatrix'*Rh.toMatrix'+L.toMatrix'*Rj.toMatrix' := by
    rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp,← map_add]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext jd)
  constructor
  · rw [← literal_row_read_map_mul h τ (B.toMatrix'.map τ*V),
      ← literal_row_read_map_mul h τ V]
    change Rh.toMatrix'.map τ*(B.toMatrix'.map τ*V)=B₁.toMatrix'.map τ*(Rh.toMatrix'.map τ*V)
    rw [← Matrix.mul_assoc,← Matrix.map_mul,eh,Matrix.map_mul,Matrix.mul_assoc]
  · rw [← literal_row_read_map_mul f τ (B.toMatrix'.map τ*V),← literal_row_read_map_mul h τ V,
      ← literal_row_read_map_mul f τ V]
    change Rj.toMatrix'.map τ*(B.toMatrix'.map τ*V)=
      B₀.toMatrix'.map τ*(Rh.toMatrix'.map τ*V)+L.toMatrix'.map τ*(Rj.toMatrix'.map τ*V)
    rw [← Matrix.mul_assoc,← Matrix.map_mul,ej]
    have e : (B₀.toMatrix'*Rh.toMatrix'+L.toMatrix'*Rj.toMatrix').map τ=
        (B₀.toMatrix'*Rh.toMatrix').map τ+(L.toMatrix'*Rj.toMatrix').map τ :=
      Matrix.ext (fun i j => map_add τ _ _)
    rw [e,Matrix.add_mul,Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,Matrix.mul_assoc]

private theorem literal_matrix_diag_entry
    {I β : Type*} [Fintype I] [DecidableEq I]
    (x : I → K) (U : Matrix I β (RatFunc K)) (i : I) (j : β) :
    ((diagonal x).map (algebraMap K (RatFunc K))*U) i j=RatFunc.C (x i)*U i j := by
  change rationalRead (diagonal x) (fun k => U k j) i=_
  rw [rationalRead_diagonal_apply,RatFunc.smul_eq_C_mul]

private theorem regular_kept_partition_block_zero
    {I A J κ κ' β : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype β] [DecidableEq β]
    (e : A ⊕ J ≃ I) (x : I → K)
    (B : (I → K) →ₗ[K] (I → K)) (B₁ : (A → K) →ₗ[K] (A → K))
    (B₀ : (A → K) →ₗ[K] (J → K)) (L : (J → K) →ₗ[K] (J → K))
    (W : Submodule K (I → K)) (W₁ : Submodule K (A → K))
    (C : ((I → K) ⧸ W) ≃ₗ[K] (κ → K))
    (C₁ : ((A → K) ⧸ W₁) ≃ₗ[K] (κ' → K))
    (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (unit : IsUnit G) (regG : ∀ i j, (G i j).intDegree≤0)
    (regU : ∀ i j, (U i j).intDegree≤0)
    (guard : ∀ (i : I) (q : ℤ), q≤0 →
      (∀ j, U i j=0 ∨ (U i j).intDegree≤q) →
      (∃ j, U i j≠0 ∧ (U i j).intDegree=q) →
      (∀ j, rationalGrowthBelow (rationalRowShift G (U i) j-RatFunc.C (x i)*U i j) (q-1)) →
      False) :
    let h := fun i => e (Sum.inl i)
    let f := fun i => e (Sum.inr i)
    let R := LinearMap.funLeft K K h
    let XJ := LinearMap.mulLeft K (x ∘ f)
    (∀ v, B v ∘ h=B₁ (v ∘ h)) →
    (∀ v, B v ∘ f=B₀ (v ∘ h)+L (v ∘ f)) →
    W.map R=W₁ →
    Disjoint W R.ker →
    (W.mkQ.comp B).ker≤R.ker →
    L.ker=LinearMap.range L →
    (∀ v, L (XJ v)=XJ (L v)) →
    let τ := algebraMap K (RatFunc K)
    let Q := (C.toLinearMap.comp W.mkQ).toMatrix'
    let D := (C.toLinearMap.comp (W.mkQ.comp B)).toMatrix'
    let T := (C.toLinearMap.comp (W.mkQ.comp (LinearMap.mulLeft K x))).toMatrix'
    let Dₐ := (C₁.toLinearMap.comp (W₁.mkQ.comp B₁)).toMatrix'
    let Tₐ := (C₁.toLinearMap.comp (W₁.mkQ.comp (LinearMap.mulLeft K (x ∘ h)))).toMatrix'
    T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ j, (fun i => U (h i) j)∈rationalPencilKernel Tₐ Dₐ 0) →
    U=0 := by
  classical
  intro h f R XJ hd bd errMap errDetect support full commute τ Q D T Dₐ Tₐ pen trans headPencil
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_linear_error_lift W R errDetect
  let F := E.toMatrix'.submatrix f id
  let Cₐ := diagonal (x ∘ h)
  let Cj := diagonal (x ∘ f)
  let CX := diagonal x
  let Lm := L.toMatrix'
  let A₀ := B₀.toMatrix'
  let A₁ := B₁.toMatrix'
  let A' := A₀-F*A₁
  let Pm := B.toMatrix'
  let H := U.submatrix h id
  let V := U.submatrix f id
  let σ := parameterShift (1:K)
  let s : RatFunc K := RatFunc.X⁻¹
  let SU := U.map σ*G
  let SH := H.map σ*G
  let SV := V.map σ*G
  have xC : CX.mulVecLin=LinearMap.mulLeft K x :=
    LinearMap.ext (fun v => funext (Matrix.mulVec_diagonal x v))
  have xL : Cj.mulVecLin=XJ :=
    LinearMap.ext (fun v => funext (Matrix.mulVec_diagonal (x ∘ f) v))
  have lM : Lm.mulVecLin=L := LinearMap.ext (fun v => LinearMap.toMatrix'_mulVec _ v)
  have nil : Lm*Lm=0 := by
    apply Matrix.toLin'.injective
    change (Lm*Lm).mulVecLin=(0 : Matrix J J K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero,lM]
    exact LinearMap.ext (fun v => LinearMap.mem_ker.mp (full.ge (LinearMap.mem_range_self _ v)))
  have comm : Lm*Cj=Cj*Lm := by
    apply Matrix.toLin'.injective
    change (Lm*Cj).mulVecLin=(Cj*Lm).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,lM,xL]
    exact LinearMap.ext commute
  have fp : F.mulVecLin=(LinearMap.funLeft K K f).comp E :=
    LinearMap.ext (fun a => funext (fun j => congrFun (LinearMap.toMatrix'_mulVec E a) (f j)))
  have cp : A'.mulVecLin=B₀-((LinearMap.funLeft K K f).comp E).comp B₁ := by
    apply LinearMap.ext
    intro v
    rw [← fp]
    change (A₀-F*A₁) *ᵥ v=B₀ v-F.mulVecLin (B₁ v)
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    rfl
  have dKer : Dₐ.mulVecLin.ker=(W₁.mkQ.comp B₁).ker := by
    have same : Dₐ.mulVecLin=C₁.toLinearMap.comp (W₁.mkQ.comp B₁) :=
      LinearMap.ext (fun v => LinearMap.toMatrix'_mulVec _ v)
    rw [same,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr C₁.injective)]
  have detect : Disjoint Dₐ.mulVecLin.ker (Lm*A').mulVecLin.ker := by
    rw [dKer,Matrix.mulVecLin_mul,lM,cp]
    apply Submodule.disjoint_def.mpr
    intro u hu hc
    have doc (v : A → K) (hv : v∈W₁) : E v ∘ h=v := sectionOn v (errMap ▸ hv)
    obtain ⟨w,hw,z⟩ := coupled_kernel_has_lift_in_partition e B B₁ B₀ L W W₁ E into
      hd bd doc full u hu hc
    exact z.symm.trans (LinearMap.mem_ker.mp (support hw))
  have dRead : Q*Pm=D := by
    change (C.toLinearMap.comp W.mkQ).toMatrix'*B.toMatrix'=(C.toLinearMap.comp (W.mkQ.comp B)).toMatrix'
    rw [← LinearMap.toMatrix'_comp,LinearMap.comp_assoc]
  have tRead : Q*CX=T := by
    apply Matrix.toLin'.injective
    change (Q*CX).mulVecLin=T.mulVecLin
    rw [Matrix.mulVecLin_mul,xC]
    exact LinearMap.ext (fun v => by
      change Q *ᵥ (LinearMap.mulLeft K x v)=T *ᵥ v
      rw [show Q=(C.toLinearMap.comp W.mkQ).toMatrix' from rfl,
        show T=(C.toLinearMap.comp (W.mkQ.comp (LinearMap.mulLeft K x))).toMatrix' from rfl,
        LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
      rfl)
  let ErrP := Pm.map τ*U-s • SU
  let ErrX := SU-CX.map τ*U
  have qp : Q.map τ*ErrP=0 := by
    change Q.map τ*(Pm.map τ*U-s • SU)=0
    rw [Matrix.mul_sub,← Matrix.mul_assoc (Q.map τ) (Pm.map τ) U,← Matrix.map_mul,dRead,
      Matrix.mul_smul]
    apply sub_eq_zero.mpr
    rw [show Q.map τ*SU=T.map τ*U by simpa only [SU,← Matrix.mul_assoc] using trans,
      pen,smul_smul,inv_mul_cancel₀ RatFunc.X_ne_zero,one_smul]
  have qx : Q.map τ*ErrX=0 := by
    change Q.map τ*(SU-CX.map τ*U)=0
    rw [Matrix.mul_sub,← Matrix.mul_assoc (Q.map τ) (CX.map τ) U,← Matrix.map_mul,tRead]
    apply sub_eq_zero.mpr
    simpa only [SU,← Matrix.mul_assoc] using trans
  have reads := literal_partition_matrix_reads h f B B₁ B₀ L hd bd U
  have ep := literal_error_matrix_reconstruct h f W C E exactOn ErrP qp
  have ex := literal_error_matrix_reconstruct h f W C E exactOn ErrX qx
  have headX : (CX.map τ*U).submatrix h id=Cₐ.map τ*H := by
    ext i j
    change (CX.map τ*U) (h i) j=(Cₐ.map τ*H) i j
    rw [literal_matrix_diag_entry,literal_matrix_diag_entry]
    rfl
  have blockX : (CX.map τ*U).submatrix f id=Cj.map τ*V := by
    ext i j
    change (CX.map τ*U) (f i) j=(Cj.map τ*V) i j
    rw [literal_matrix_diag_entry,literal_matrix_diag_entry]
    rfl
  have hs : SU.submatrix h id=SH := by ext i j; rfl
  have js : SU.submatrix f id=SV := by ext i j; rfl
  have paEq : ErrP.submatrix h id=A₁.map τ*H-s • SH := by
    change (Pm.map τ*U).submatrix h id-s • SU.submatrix h id=_
    rw [reads.1,hs]
  have pjEq : ErrP.submatrix f id=A₀.map τ*H+Lm.map τ*V-s • SV := by
    change (Pm.map τ*U).submatrix f id-s • SU.submatrix f id=_
    rw [reads.2,js]
  have xaEq : ErrX.submatrix h id=SH-Cₐ.map τ*H := by
    change SU.submatrix h id-(CX.map τ*U).submatrix h id=_
    rw [hs,headX]
  have xjEq : ErrX.submatrix f id=SV-Cj.map τ*V := by
    change SU.submatrix f id-(CX.map τ*U).submatrix f id=_
    rw [js,blockX]
  have blockEq : Lm.map τ*V+A'.map τ*H=s • (SV-F.map τ*SH) := by
    change ErrP.submatrix f id=F.map τ*ErrP.submatrix h id at ep
    rw [pjEq,paEq,Matrix.mul_sub,Matrix.mul_smul] at ep
    have cpMap : A'.map τ=A₀.map τ-F.map τ*A₁.map τ := by
      rw [← Matrix.map_mul]
      exact Matrix.ext (fun i j => map_sub τ (A₀ i j) ((F*A₁) i j))
    rw [cpMap,Matrix.sub_mul,Matrix.mul_assoc,smul_sub]
    calc
      _ = (A₀.map τ*H+Lm.map τ*V-s • SV) +
        (s • SV-F.map τ*(A₁.map τ*H)) := by abel
      _ = _ := by rw [ep]; abel
  have clockEq : SV-Cj.map τ*V=F.map τ*(SH-Cₐ.map τ*H) := by
    change ErrX.submatrix f id=F.map τ*ErrX.submatrix h id at ex
    rwa [xjEq,xaEq] at ex
  obtain ⟨hz,vz⟩ := rational_regular_full_block_collapse Tₐ Dₐ Cₐ Lm (x ∘ f) A' F G H V unit regG
    (fun i j => regU (f i) j) nil comm detect headPencil (fun i => guard (f i)) blockEq clockEq
  ext i j
  obtain ⟨k,rfl⟩ := e.surjective i
  rcases k with k | k
  · exact congrArg (fun M : Matrix A β (RatFunc K) => M k j) hz
  · exact congrArg (fun M : Matrix J β (RatFunc K) => M k j) vz

/-- The late-deletion signed collapse only uses the actual kept
block and relative cuts. It keeps the supplied transfer unchanged. -/
theorem ResidualBand.late_pivot_regular_block_collapses_of_kept
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g a b h c bound : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a0 : 0<a) (ab : a≤b) (bh : b≤h) (hc : h≤c) (bl : b≤d+1)
    (grade : ∀ k : ℤ, -(↑bound : ℤ)≤k → k≤0 → (k:K)-2≠0)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
    let T₀ := P.bandTransport.vecMulLinear
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    (let I := PhysicalPrefix (d+1) b
    let J := PhysicalInterval (d+1) a b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let wB : I → K := fun i => w i.val
    let wJ : J → K := wB ∘ f
    let π := deleteAlong wB p
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ∃ pJ : J, f pJ=p ∧
      let q := physicalLateBlock a0 pJ
      let Bq := ((deleteAlong wB (f pJ)).comp B.mulVecLin).comp (insertWithout (f pJ))
      let L' := ((deleteAlong wJ pJ).comp L.mulVecLin).comp (insertWithout pJ)
      let X' := LinearMap.mulLeft K (fun j : {i : J // i≠pJ} => P.x j.val.val)
      (((LinearMap.funLeft K K q).comp Bq).comp (extendColumn q)=L') ∧
      L'.ker=LinearMap.range L' ∧ finrank K L'.ker=g-1 ∧
      (∀ z, L' (X' z)=X' (L' z)) ∧
      π (fun i : I => P.x i.val*w i.val)=0) →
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
      let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UB p j
      UB=vecMulVec (τ ∘ u) l := by
  classical
  intro T₀ I x rankA rankB invis before hp kept L U G Q D T τ regHead regG
    rationalUnit pen trans lower V₂ V₁ G₀ G₁ inj unit law jet
  have b0 : 0<b := a0.trans_le ab
  let bc := bh.trans hc
  let B := PhysicalPrefix (d+1) b
  let A := PhysicalPrefix (d+1) a
  let J := PhysicalInterval (d+1) a b
  let iB := physicalPrefixInclusion (n := d+1) bc
  let iA := physicalPrefixInclusion (n := d+1) (ab.trans bc)
  let f := physicalIntervalInclusion (n := d+1) (c := b) a0
  let u : B → K := fun i => w i.val
  let UB := U.submatrix iB id
  let UA := U.submatrix iA id
  let LB := (Module.finBasis K ((B → K) ⧸ prefixErrors P.W b)).equivFun
  let LA := (Module.finBasis K ((A → K) ⧸ prefixErrors P.W a)).equivFun
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have stepB := physicalPrefix_rational_matrix_transfer_restrict P.primitiveMatrix tri P.x P.W bc LB L
    U G penCol trans
  have stepA := physicalPrefix_rational_matrix_transfer_restrict P.primitiveMatrix tri P.x P.W (ab.trans bc) LA L
    U G penCol trans
  have regB (i : B) (j : β) : (UB i j).intDegree≤0 := regHead (physicalPrefixInclusion bh i) j
  obtain ⟨pJ,fp,projected,full,dim,comm,zeroClk⟩ := kept
  subst p
  let B' := {i : B // i≠f pJ}
  let J' := {i : J // i≠pJ}
  let h' := physicalLateHead ab a0 pJ
  let f' := physicalLateBlock a0 pJ
  let e' := physicalLateSplit ab a0 pJ
  let π := deleteAlong u (f pJ)
  let ι := insertWithout (K := K) (f pJ)
  let W := prefixErrors P.W b
  let W' := W.map π
  let M : Matrix B B K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let M' := (π.comp M.mulVecLin).comp ι
  let M₁ : Matrix A A K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let M₀ := ((LinearMap.funLeft K K f').comp M').comp (extendColumn h')
  let N : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let N' := ((deleteAlong (u ∘ f) pJ).comp N.mulVecLin).comp (insertWithout pJ)
  let x' : B' → K := fun i => P.x i.val.val
  let R := LinearMap.funLeft K K h'
  have ⟨support,mapW,detect⟩ :=
    P.late_pivot_kernel_supported_of_kept_block origin top tri large ab a0 bl w hw pJ
      rankA rankB invis before hp projected dim
  have ⟨hd,bd⟩ := physicalLate_projected_primitive_parts ab a0 pJ P.primitiveMatrix tri u before
  obtain ⟨C,pp,tt⟩ := P.anchored_prefix_projected_transfer_of_invisible origin top tri b0 bl w hw
    (f pJ) invis LB (1:K) (RatFunc.X : RatFunc K) UB G stepB.1 stepB.2 hp
  let Z := π.toMatrix'.map τ*UB
  let Q' := (C.toLinearMap.comp W'.mkQ).toMatrix'
  let D' := (C.toLinearMap.comp (W'.mkQ.comp M')).toMatrix'
  let T' := (C.toLinearMap.comp (W'.mkQ.comp (LinearMap.mulLeft K x'))).toMatrix'
  let rP := (u (f pJ))⁻¹ • (LinearMap.proj (f pJ) : (B → K) →ₗ[K] K)
  let δ := W'.mkQ (π (fun i : B => P.x i.val*w i.val))
  let C' := (C.toLinearMap.comp (rP.smulRight δ)).toMatrix'
  have d0 : δ=0 := by
    change W'.mkQ (π (fun i : B => P.x i.val*w i.val))=0
    rw [zeroClk,map_zero]
  have C0 : C'=0 := by
    have eq : rP.smulRight δ=0 := by
      apply LinearMap.ext
      intro v
      change rP v • δ=0
      rw [d0,smul_zero]
    change (C.toLinearMap.comp (rP.smulRight δ)).toMatrix'=0
    rw [eq,LinearMap.comp_zero,map_zero]
  have pz : T'.map τ*Z=(RatFunc.X : RatFunc K) • (D'.map τ*Z) := by
    change T'.map τ*Z+C'.map τ*UB=(RatFunc.X : RatFunc K) • (D'.map τ*Z) at pp
    simpa only [C0,Matrix.map_zero _ (map_zero _),Matrix.zero_mul,add_zero] using pp
  have tz : Q'.map τ*Z.map (parameterShift (1:K))*G=T'.map τ*Z := by
    change Q'.map τ*Z.map (parameterShift (1:K))*G=T'.map τ*Z+C'.map τ*UB at tt
    simpa only [C0,Matrix.map_zero _ (map_zero _),Matrix.zero_mul,add_zero] using tt
  have rowZ (i : B') (j : β) : Z i j=UB i.val j-τ (u i.val/u (f pJ))*UB (f pJ) j :=
    deleteAlong_map_mul_apply u (f pJ) τ UB i j
  have regZ (i : B') (j : β) : (Z i j).intDegree≤0 := by
    rw [rowZ,sub_eq_add_neg]
    apply rational_intDegree_add_le_of_nonneg le_rfl (regB i.val j)
    rw [RatFunc.intDegree_neg]
    change ((algebraMap K (RatFunc K)) (u i.val/u (f pJ))*UB (f pJ) j).intDegree≤0
    rw [RatFunc.algebraMap_eq_C]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (regB (f pJ) j)
  have headSame : Z.submatrix h' id=UA := by
    ext i j
    change Z (h' i) j=UA i j
    rw [rowZ]
    change UA i j-τ (w i.val/u (f pJ))*UB (f pJ) j=UA i j
    rw [before,zero_div,map_zero,zero_mul,sub_zero]
  have headPen (j : β) : (fun i => Z (h' i) j)∈rationalPencilKernel
      ((LA.toLinearMap.comp (prefixClock P.x P.W a)).toMatrix')
      ((LA.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W a)).toMatrix') 0 := by
    have exc (i : A) : Z (h' i) j=UA i j :=
      congrArg (fun M : Matrix A β (RatFunc K) => M i j) headSame
    rw [show (fun i => Z (h' i) j)=(fun i => UA i j) from funext exc]
    apply (rationalPencil_columns_iff_matrix _ _ 0 UA).mpr _ j
    simpa only [map_zero,add_zero] using stepA.1
  have guard (i : B') (k : ℤ) (nonpos : k≤0) (rowCap : ∀ j, Z i j=0 ∨ (Z i j).intDegree≤k)
      (peak : ∃ j, Z i j≠0 ∧ (Z i j).intDegree=k)
      (tiny : ∀ j, rationalGrowthBelow
        (rationalRowShift G (Z i) j-RatFunc.C (x' i)*Z i j) (k-1)) : False := by
    obtain ⟨j,nz,deg⟩ := peak
    let coeff : I → K := Pi.single (iB i.val) 1-(u i.val*(u (f pJ))⁻¹) • Pi.single (iB (f pJ)) 1
    have rowEq : (τ ∘ coeff) ᵥ* U=Z i := by
      rw [pivot_subtracted_row_is_constant_read U iB u (f pJ) i.val]
      funext j
      have eq := rowZ i j
      change UB i.val j-τ (u i.val)*(τ ((u (f pJ))⁻¹)*UB (f pJ) j)=Z i j
      rw [eq,div_eq_mul_inv,map_mul,mul_assoc]
    have low := lower coeff j (by rwa [rowEq])
    rw [rowEq,deg] at low
    have factor := grade k low nonpos
    exact rational_clock_no_two_lower_grades _ _ _ G regG (x' i) (Z i) k rowCap
      ⟨j,nz,deg⟩ tiny factor inj unit law jet
  have zz := regular_kept_partition_block_zero e' x' M' M₁.mulVecLin M₀ N' W'
    (prefixErrors P.W a) C LA Z G rationalUnit regG regZ guard hd bd mapW detect support full comm
    pz tz headPen
  refine ⟨bc,?_⟩
  ext i j
  by_cases hit : i=f pJ
  · subst i
    change UB (f pJ) j=τ (u (f pJ))*(τ ((u (f pJ))⁻¹)*UB (f pJ) j)
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hp,map_one,one_mul]
  · let k : B' := ⟨i,hit⟩
    have zero : Z k j=0 := congrArg (fun M : Matrix B' β (RatFunc K) => M k j) zz
    rw [rowZ] at zero
    change UB i j=τ (u i)*(τ ((u (f pJ))⁻¹)*UB (f pJ) j)
    rw [← mul_assoc,← map_mul,← div_eq_mul_inv]
    exact sub_eq_zero.mp zero

/-- In the actual late-pivot allocation u=g−1, v=g, the original
preceding state is a multiple of its selected invisible error.
This uses the literal kept block and the same G, with an explicit
signed-grade prohibition instead of a total width premise. It does
not assert nonvanishing of the line coefficient at the late pivot. -/
theorem ResidualBand.first_deficient_late_pivot_regular_block_collapses_at_terminal_cut
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g)
    (grade : ∀ k : ℤ, -(↑(2*g*g+5*g-2) : ℤ)≤k → k≤0 → (k:K)-2≠0)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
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
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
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
      let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UB p j
      UB=vecMulVec (τ ∘ u) l := by
  classical
  intro T₀ C₀ e h c hc I x ha hb short cut rankA rankB invis before hp L U G Q D T τ regHead regG
    rationalUnit pen trans lower V₂ V₁ G₀ G₁ inj unit law jet
  have paidRank := P.first_deficient_terminal_rank_of_cut tri origin top cut
  have bh : b≤h := by
    have ehead := (P.first_deficient_block_of_terminal_rank tri origin top large short paidRank).2.1
    change e g+1=h at ehead
    rw [hb,← ehead]
    exact (rowEnd_mono (T := T₀) (Y := C₀ ⊓ annih P.W) (Nat.sub_le g 1)).trans (Nat.le_succ _)
  have a0 : 0<a := by rw [ha]; exact Nat.succ_pos _
  have bl : b≤d+1 := hb ▸ rowEnd_le _
  have more : finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) := by
    rw [rankA,rankB]
    omega
  exact P.late_pivot_regular_block_collapses_of_kept origin top tri large a0 ab bh hc bl grade w hw p
    rankA rankB invis before hp
    (P.first_deficient_late_pivot_kept_block_at_terminal_cut origin top tri large a b ab a0 w hw p
      ha hb short cut more invis before hp) L U G regHead regG rationalUnit pen trans lower inj unit law jet

/-- In the actual late-pivot allocation u=g−1, v=g, the original
preceding state is a multiple of its selected invisible error.
This uses the literal kept block and the same G, with the explicit
extra endpoint unit of the terminal degree prohibition. It does
not assert nonvanishing of the line coefficient at the late pivot. -/
theorem ResidualBand.first_deficient_late_pivot_regular_block_collapses_of_two
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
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
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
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
      let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UB p j
      UB=vecMulVec (τ ∘ u) l := by
  intro T₀ C₀ e h c hc I x ha hb short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  have nd : d+1=2*g*g+5*g :=
    ((P.anchored_rows (e := 0) tri origin top).first_deficient large near short).1
  have posD : 0<d := by
    have prod : 0<g*g := Nat.mul_pos (by omega) (by omega)
    omega
  have pred : 2*g*g+5*g-2=d-1 := by omega
  have grade (k : ℤ) (lo : -(↑(2*g*g+5*g-2) : ℤ)≤k) (hi : k≤0) : (k:K)-2≠0 := by
    rw [pred] at lo
    exact degree_two_guard posD units endUnit lo hi
  exact P.first_deficient_late_pivot_regular_block_collapses_at_terminal_cut origin top tri large grade a b ab w hw p ha hb short cut

theorem ResidualBand.first_deficient_late_pivot_regular_block_collapses
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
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
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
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
      let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UB p j
      UB=vecMulVec (τ ∘ u) l := by
  exact P.first_deficient_late_pivot_regular_block_collapses_of_two origin top tri (by omega : 2≤g) near units endUnit a b ab w hw p

end RKResearch.Certified.Graded.Chronological
