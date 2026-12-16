module

public import RKCert.ReviewedNative.Chronological.AnchoredEarlyPivotCancellation
public import RKCert.ReviewedNative.Chronological.AnchoredNoDeletionRegularBlockCollapse
public import RKCert.ReviewedNative.Chronological.AnchoredLatePivotRegularBlockCollapse
public import RKCert.ReviewedNative.Chronological.AnchoredFirstVisiblePrefixSelection
import RKCert.ReviewedNative.Chronological.AnchoredPrecedingProjectionPair
import RKCert.ReviewedNative.Chronological.RationalRegularResidueRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual first fully visible prefix has one live error line -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

variable {K : Type*} [Field K]

set_option maxHeartbeats 1800000

/-- For the same guarded normalized terminal transfer in every
actual preceding allocation, the first fully error-visible
physical prefix is exactly an error line. Its scalar row is
obtained by the literal nonzero pivot value on that prefix.
The row's constant residue is nonzero on a right eigendirection
of the original transfer. The primitive and clock reads of this
same error line are errors through that prefix. -/
theorem ResidualBand.first_deficient_first_full_visible_line_of_two
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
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
    ∃ (F : ℕ) (Fh : F≤h), finrank K (prefixErrors P.W F)=g ∧
      (∀ j<F, finrank K (prefixErrors P.W j)<g) ∧
      ∃ w∈P.W, ∃ p : PhysicalPrefix (d+1) F, w p.val≠0 ∧
        let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
        let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
        let wF : PhysicalPrefix (d+1) F → K := fun i => w i.val
        UF=vecMulVec (τ ∘ wF) l ∧
        (∃ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z ∧ (infinityResidue ∘ l) ⬝ᵥ z≠0) ∧
        (∃ wX∈P.W, ∀ i : PhysicalPrefix (d+1) F, P.x i.val*w i.val=wX i.val) ∧
        wF∈(prefixPrimitive P.primitiveMatrix P.W F).ker := by
  classical
  intro T₀ C₀ e h c hc I x short L U G Q D T τ regHead regG rationalUnit pen tr lower shift prim cap
    V₂ V₁ G₀ G₁ injective unit0 law jet
  have matching := proper_clock_first_jet_matching (fun i : {i : I // x i≠0} => x i.val) V₂ V₁ G₀ G₁ jet
  have lg : 2≤g := by omega
  have raw := P.first_deficient_block tri origin top lg near short
  have rankW : finrank K P.W=g := raw.1
  have endH : e g+1=h := raw.2.1
  have endC : c≤d+1 := by
    have ng : g*g≤2*g*g := Nat.mul_le_mul_right g (by omega : g≤2*g)
    exact (Nat.add_le_add_right ng _).trans near
  have posC : 0<c := by
    have mul : 0<g*g := Nat.mul_pos (by omega) (by omega)
    change 0<g*g+5*g
    omega
  have rankC : finrank K (prefixErrors P.W c)=g :=
    ((P.anchored_prefix_primitive_duality origin top tri posC endC).2.1).symm.trans
      (P.first_deficient_prefix_kernel tri origin top lg near short).2
  have rankH : finrank K (prefixErrors P.W h)=g := by
    let W := prefixErrors P.W c
    let R := physicalPrefixRestriction (K := K) (n := d+1) hc
    have see := P.first_deficient_terminal_errors_visible tri origin top lg near short
    have inj : Function.Injective (R.domRestrict W) := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro v hv
      apply (Submodule.mem_bot K).mpr
      apply Subtype.ext
      exact Submodule.disjoint_def.mp see v.val v.property
        (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv))
    have mapR : W.map R=prefixErrors P.W h := by
      apply le_antisymm
      · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
        exact ⟨w,hw,rfl⟩
      · rintro _ ⟨w,hw,rfl⟩
        exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have dim := LinearMap.finrank_range_of_inj inj
    rw [LinearMap.range_domRestrict,mapR,rankC] at dim
    exact dim
  let a := e (g-2)+1
  let b := e (g-1)
  have bh : b≤h := (rowEnd_mono (T := T₀) (Y := C₀ ⊓ annih P.W) (Nat.sub_le g 1)).trans
    ((Nat.le_succ (e g)).trans (endH ▸ le_rfl))
  let B := PhysicalPrefix (d+1) b
  let UB := U.submatrix (physicalPrefixInclusion (bh.trans hc)) id
  obtain ⟨ab,alloc⟩ := P.first_deficient_preceding_projection_pair_of_two origin top tri large near a b rfl rfl short
  have b0 : 0<b := (Nat.succ_pos (e (g-2))).trans_le ab
  have shape : (finrank K (prefixErrors P.W b)=g-1 ∧ UB=0) ∨
      (finrank K (prefixErrors P.W b)=g ∧ ∃ w∈P.W, w≠0 ∧
        ∃ l : β → RatFunc K, UB=vecMulVec (τ ∘ (fun i : B => w i.val)) l) := by
    rcases alloc with ⟨rankA,rankB⟩ | ⟨rankB,w,hw,invA,invB,kerA,kerB,cases⟩
    · left
      obtain ⟨_,zero⟩ := P.first_deficient_no_deletion_regular_block_collapses_of_two origin top tri large near
        units endUnit a b ab rfl rfl short rankA rankB L U G regHead regG rationalUnit pen tr lower
        injective unit0 law jet
      exact ⟨rankB,zero⟩
    · right
      refine ⟨rankB,w,hw,?_⟩
      rcases cases with ⟨rankA,before,p,live,_,_,_⟩ | ⟨rankA,p,live,liveB,_,_,_⟩
      · have head (i : PhysicalPrefix (d+1) a) : w i.val=0 := congrFun before i
        obtain ⟨_,line⟩ := P.first_deficient_late_pivot_regular_block_collapses_of_two origin top tri large near
          units endUnit a b ab w hw p rfl rfl short rankA rankB invB head live L U G regHead regG
          rationalUnit pen tr lower injective unit0 law jet
        exact ⟨fun w0 => live (congrFun w0 p.val),_,line⟩
      · obtain ⟨_,_,line⟩ := P.first_deficient_early_pivot_regular_block_collapses_of_two origin top tri large near
          units endUnit a b ab w hw p rfl rfl short rankA rankB invB live L U G regHead regG
          rationalUnit pen tr lower shift prim cap injective unit0 law jet
        exact ⟨fun w0 => live (congrFun w0 p.val),_,line⟩
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  obtain ⟨F,Fh,rankF,first,w,hw,p,hp,line⟩ :=
    physicalPrefix_first_full_visible_line b0 bh hc (hc.trans endC) (by omega : 0<g)
      P.primitiveMatrix tri P.x P.W rankW rankH L U G rationalUnit penCol tr shape
  let A := PhysicalPrefix (d+1) F
  let fc := Fh.trans hc
  let iF := physicalPrefixInclusion (n := d+1) fc
  let UF := U.submatrix iF id
  let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
  let l₀ := infinityResidue ∘ l
  let wF : A → K := fun i => w i.val
  change UF=vecMulVec (τ ∘ wF) l at line
  have regF (i : A) (j : β) : (UF i j).intDegree≤0 := regHead (physicalPrefixInclusion Fh i) j
  have regL (j : β) : (l j).intDegree≤0 := by
    change ((algebraMap K (RatFunc K)) ((w p.val)⁻¹)*UF p j).intDegree≤0
    rw [RatFunc.algebraMap_eq_C]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (regF p j)
  have const (i : A) : infinityResidue ∘ UF i=w i.val • l₀ := by
    funext j
    change infinityResidue (UF i j)=w i.val*infinityResidue (l j)
    rw [line]
    change infinityResidue ((algebraMap K (RatFunc K)) (w i.val)*l j)=_
    rw [RatFunc.algebraMap_eq_C,infinityResidue_mul (RatFunc.intDegree_C _).le (regL j),infinityResidue_const]
  obtain ⟨ξ,z,_,eig,err,errNZ⟩ :=
    P.first_deficient_terminal_clock_error_witness_of_two origin top tri large near short L U G
      regHead regG tr shift prim cap injective law matching
  let errC : I → K := fun i =>
    (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
  obtain ⟨w0,hw0,ew⟩ := err
  change (fun i : I => w0 i.val)=errC at ew
  have errHead : (fun i : A => errC (iF i))≠0 := by
    intro zero
    have hz : errC∈(physicalPrefixRestriction (K := K) (n := d+1) fc).ker :=
      LinearMap.mem_ker.mpr zero
    exact errNZ (Submodule.disjoint_def.mp
      (prefix_errors_disjoint_of_equal_finrank P.W fc (rankF.trans rankC.symm)) errC
      ⟨w0,hw0,ew⟩ hz)
  let s := l₀ ⬝ᵥ z
  have errRead (i : A) : errC (iF i)=ξ*(w i.val*s)-P.x i.val*(w i.val*s) := by
    have shiftEq := rationalRowShift_regular_constant G regG (UF i) (regF i) (P.x i.val)
    change errC (iF i)=_
    change (fun j => infinityResidue ((rationalRowShift G (UF i)-P.x i.val • UF i) j)) ⬝ᵥ z=_
    rw [shiftEq,const]
    simp only [sub_dotProduct,← Matrix.dotProduct_mulVec,eig,dotProduct_smul,
      smul_dotProduct,smul_eq_mul]
    rfl
  have s0 : s≠0 := by
    intro z0
    apply errHead
    funext i
    rw [errRead,z0,mul_zero,mul_zero,mul_zero,sub_zero,Pi.zero_apply]
  let wX := ξ • w-s⁻¹ • w0
  have lift : ∃ wX∈P.W, ∀ i : A, P.x i.val*w i.val=wX i.val := by
    refine ⟨wX,P.W.sub_mem (P.W.smul_mem _ hw) (P.W.smul_mem _ hw0),?_⟩
    intro i
    have eq := congrFun ew (iF i)
    change w0 i.val=errC (iF i) at eq
    change P.x i.val*w i.val=ξ*w i.val-s⁻¹*w0 i.val
    rw [eq,errRead]
    field_simp [s0]
    ring
  obtain ⟨j,j0⟩ : ∃ j, l₀ j≠0 := by
    by_contra! all
    have zero : l₀=0 := funext all
    exact s0 (by change l₀ ⬝ᵥ z=0; rw [zero,zero_dotProduct])
  let LF := (Module.finBasis K ((A → K) ⧸ prefixErrors P.W F)).equivFun
  let DF := (LF.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W F)).toMatrix'
  let TF := (LF.toLinearMap.comp (prefixClock P.x P.W F)).toMatrix'
  have step := physicalPrefix_rational_matrix_transfer_restrict P.primitiveMatrix tri P.x P.W fc LF L
    U G penCol tr
  have penF : ∀ j, (fun i => UF i j)∈rationalPencilKernel TF DF 0 :=
    (rationalPencil_columns_iff_matrix TF DF 0 UF).mpr (by simpa only [map_zero,add_zero] using step.1)
  let v := fun i => UF i j
  have mem := rationalPencil_regular_constant_kernel TF DF v (fun i => regF i j) (penF j)
  have memPrim : (infinityResidue ∘ v)∈(prefixPrimitive P.primitiveMatrix P.W F).ker := by
    apply LinearMap.mem_ker.mpr
    apply LF.injective
    rw [map_zero]
    exact (LinearMap.toMatrix'_mulVec (LF.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W F)) _).symm.trans
      (LinearMap.mem_ker.mp mem)
  have scale : (infinityResidue ∘ v)=l₀ j • wF := by
    funext i
    change infinityResidue (UF i j)=l₀ j*w i.val
    have eq := congrFun (const i) j
    change infinityResidue (UF i j)=w i.val*l₀ j at eq
    exact eq.trans (mul_comm _ _)
  rw [scale] at memPrim
  have ker := Submodule.smul_mem (prefixPrimitive P.primitiveMatrix P.W F).ker (l₀ j)⁻¹ memPrim
  rw [smul_smul,inv_mul_cancel₀ j0,one_smul] at ker
  exact ⟨F,Fh,rankF,first,w,hw,p,hp,line,⟨ξ,z,eig,s0⟩,lift,ker⟩

theorem ResidualBand.first_deficient_first_full_visible_line
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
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
    ∃ (F : ℕ) (Fh : F≤h), finrank K (prefixErrors P.W F)=g ∧
      (∀ j<F, finrank K (prefixErrors P.W j)<g) ∧
      ∃ w∈P.W, ∃ p : PhysicalPrefix (d+1) F, w p.val≠0 ∧
        let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
        let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
        let wF : PhysicalPrefix (d+1) F → K := fun i => w i.val
        UF=vecMulVec (τ ∘ wF) l ∧
        (∃ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z ∧ (infinityResidue ∘ l) ⬝ᵥ z≠0) ∧
        (∃ wX∈P.W, ∀ i : PhysicalPrefix (d+1) F, P.x i.val*w i.val=wX i.val) ∧
        wF∈(prefixPrimitive P.primitiveMatrix P.W F).ker := by
  exact P.first_deficient_first_full_visible_line_of_two origin top tri (by omega : 2≤g) near units endUnit

end RKResearch.Certified.Graded.Chronological
