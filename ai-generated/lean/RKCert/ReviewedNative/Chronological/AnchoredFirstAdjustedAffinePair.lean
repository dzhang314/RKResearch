module

public import RKCert.ReviewedNative.Chronological.AnchoredFirstFullVisibleLine
public import RKCert.ReviewedNative.Chronological.AnchoredAdjustedLineEquations
public import RKCert.ReviewedNative.Chronological.RationalAdjustedAffinePair
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual first adjusted affine pair in the guarded transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

variable {K : Type*} [Field K]

set_option maxHeartbeats 2200000

/-- The same normalized terminal rational transfer has an actual
first adjusted nonzero row before its normalizing cut. Together
with the literal error-line pivot, it yields two independent affine
factors. The row multiplier has parameter numerator and a shifted
nonconstant affine denominator. The fixed clock and primitive
corrections for all physical rows are supplied for continuation. -/
theorem ResidualBand.first_deficient_first_adjusted_affine_pair_of_two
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
    ∃ w∈P.W, ∃ wX∈P.W, ∃ wB∈P.W, ∃ (p i : I) (l f : β → RatFunc K),
      w p.val≠0 ∧ p.val.val < i.val.val ∧ i.val.val < h ∧ f≠0 ∧
      let Z := U-vecMulVec (τ ∘ (fun k : I => w k.val)) l
      let B := P.primitiveMatrix.submatrix (Subtype.val : I → Fin (d+1)) Subtype.val
      let X : RatFunc K := RatFunc.X
      let δ : I → K := fun k => x k*w k.val-wX k.val
      let γ : I → K := fun k => (B *ᵥ (fun k : I => w k.val)) k-wB k.val
      let a := B i i
      let A := RatFunc.C (x i)-RatFunc.C a*X
      let N := RatFunc.C (γ i)*X-RatFunc.C (δ i)
      let Δ := x i*γ i-a*δ i
      (∀ k, k.val.val < i.val.val → Z k=0) ∧ (∀ k,
        rationalRowShift G (Z k)=x k • Z k+δ k • l ∧
        rationalRowShift G (Z k)=X • ((∑ j, B k j • Z j)+γ k • l)) ∧
      Δ≠0 ∧ γ i≠0 ∧ l=A • f ∧ Z i=N • f ∧
      parameterShift (1:K) N • rationalRowShift G f=(X*RatFunc.C Δ) • f := by
  classical
  intro T₀ C₀ e h c hc I x short L U G Q D T τ regHead regG rationalUnit pen tr lower shift prim cap
    V₂ V₁ G₀ G₁ injective unit0 law jet
  have lg : 2≤g := by omega
  obtain ⟨F,Fh,rankF,first,w,hw,p,hp,line,eigen,⟨wX,hwX,xEq⟩,primF⟩ :=
    P.first_deficient_first_full_visible_line_of_two origin top tri large near units endUnit short L U G
      regHead regG rationalUnit pen tr lower shift prim cap injective unit0 law jet
  let Fp := PhysicalPrefix (d+1) F
  let H := PhysicalPrefix (d+1) h
  let fc := Fh.trans hc
  let hF := physicalPrefixInclusion (n := d+1) fc
  let hH := physicalPrefixInclusion (n := d+1) hc
  let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let Bf : Matrix Fp Fp K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let v : I → K := fun i => w i.val
  let vF : Fp → K := fun i => w i.val
  let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*U (hF p) j
  let Z := U-vecMulVec (τ ∘ v) l
  let X : RatFunc K := RatFunc.X
  change U.submatrix hF id=vecMulVec (τ ∘ v ∘ hF) l at line
  have F₀ : 0<F := lt_trans p.property.1 p.property.2
  have endC : c≤d+1 := by
    have ng : g*g≤2*g*g := Nat.mul_le_mul_right g (by omega : g≤2*g)
    exact (Nat.add_le_add_right ng _).trans near
  have posC : 0<c := F₀.trans_le fc
  have rankC : finrank K (prefixErrors P.W c)=g :=
    ((P.anchored_prefix_primitive_duality origin top tri posC endC).2.1).symm.trans
      (P.first_deficient_prefix_kernel tri origin top lg near short).2
  have detect := prefix_errors_disjoint_of_equal_finrank P.W fc (rankF.trans rankC.symm)
  have penCol : T.map τ*U=X • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have memB : (Bf *ᵥ vF)∈prefixErrors P.W F :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp primF)
  obtain ⟨wB,hwB,bEq⟩ := memB
  let vX : I → K := fun i => wX i.val
  let vB : I → K := fun i => wB i.val
  let δ : I → K := fun k => x k*v k-vX k
  let γ : I → K := fun k => (B *ᵥ v) k-vB k
  have readX : ((diagonal x) *ᵥ v) ∘ hF=vX ∘ hF := by
    funext i
    exact (Matrix.mulVec_diagonal x v (hF i)).trans (xEq i)
  have readB : (B *ᵥ v) ∘ hF=vB ∘ hF := by
    have ca (i j : I) (ij : i.val.val<j.val.val) : B i j=0 := tri i.val j.val ij
    exact (physicalPrefix_mulVec_head fc F₀ B ca v).trans bEq.symm
  have eqs := physicalPrefix_adjusted_line_equations P.primitiveMatrix tri P.x P.W fc F₀ detect
    L U G v vX vB ⟨w,hw,rfl⟩ ⟨wX,hwX,rfl⟩ ⟨wB,hwB,rfl⟩ l penCol tr line readX readB
  have row (k : I) : Z k=U k-v k • l := by
    funext j
    change U k j-(algebraMap K (RatFunc K)) (v k)*l j=U k j-v k • l j
    rw [RatFunc.smul_eq_C_mul,RatFunc.algebraMap_eq_C]
  have fzero (k : Fp) : Z (hF k)=0 := by
    funext j
    change U (hF k) j-τ (v (hF k))*l j=0
    exact sub_eq_zero.mpr (congrArg (fun A : Matrix Fp β (RatFunc K) => A k j) line)
  have regL (j : β) : (l j).intDegree≤0 := by
    change ((algebraMap K (RatFunc K)) ((w p.val)⁻¹)*U (hF p) j).intDegree≤0
    rw [RatFunc.algebraMap_eq_C]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le
      (regHead (physicalPrefixInclusion Fh p) j)
  obtain ⟨ξ,z,_,res⟩ := eigen
  have resL : (infinityResidue ∘ l)≠0 := by
    intro e0
    apply res
    change (infinityResidue ∘ l) ⬝ᵥ z=0
    rw [e0,zero_dotProduct]
  obtain ⟨j,j₀⟩ : ∃ j, infinityResidue (l j)≠0 := by
    by_contra! all
    exact resL (funext all)
  have live : ∃ k : H, Z (hH k)≠0 := by
    by_contra! no
    let LH := (Module.finBasis K ((H → K) ⧸ prefixErrors P.W h)).equivFun
    let DH := (LH.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W h)).toMatrix'
    let TH := (LH.toLinearMap.comp (prefixClock P.x P.W h)).toMatrix'
    let u := fun k : H => U (hH k) j
    let wH : H → K := fun k => w k.val
    have penH := (rationalPencil_columns_iff_matrix TH DH 0 (U.submatrix hH id)).mpr (by
      simpa only [map_zero,add_zero] using (physicalPrefix_rational_matrix_transfer_restrict
        P.primitiveMatrix tri P.x P.W hc LH L U G penCol tr).1) j
    have reg (k : H) : (u k).intDegree≤0 := regHead k j
    have r := rationalPencil_regular_constant_kernel TH DH u reg penH
    have mul (k : H) : u k=RatFunc.C (wH k)*l j := by
      have eq := congrFun (no k) j
      change U (hH k) j-τ (v (hH k))*l j=0 at eq
      refine (sub_eq_zero.mp eq).trans ?_
      change (algebraMap K (RatFunc K)) (wH k)*l j=RatFunc.C (wH k)*l j
      rw [RatFunc.algebraMap_eq_C]
    have residue : infinityResidue ∘ u=infinityResidue (l j) • wH := by
      funext k
      change infinityResidue (u k)=infinityResidue (l j)*wH k
      rw [mul,infinityResidue_mul (RatFunc.intDegree_C _).le (regL j),infinityResidue_const,mul_comm]
    have chart : infinityResidue ∘ u∈(prefixPrimitive P.primitiveMatrix P.W h).ker := by
      apply LinearMap.mem_ker.mpr
      apply LH.injective
      rw [map_zero]
      exact (LinearMap.toMatrix'_mulVec (LH.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W h)) _).symm.trans
        (LinearMap.mem_ker.mp r)
    rw [residue] at chart
    have wKer := Submodule.smul_mem (prefixPrimitive P.primitiveMatrix P.W h).ker
      (infinityResidue (l j))⁻¹ chart
    rw [smul_smul,inv_mul_cancel₀ j₀,one_smul] at wKer
    have sep := P.first_deficient_prefix_primitive_detects_errors tri origin top lg near
      (le_refl h) short
    have bot := Submodule.disjoint_def.mp sep wH wKer ⟨w,hw,rfl⟩
    exact hp (congrFun bot (physicalPrefixInclusion Fh p))
  let Hit (n : ℕ) := ∃ k : I, k.val.val=n ∧ Z k≠0
  obtain ⟨k0,kNZ⟩ := live
  have some : ∃ n, Hit n := ⟨k0.val.val,hH k0,rfl,kNZ⟩
  obtain ⟨i,inFind,i₀⟩ := Nat.find_spec some
  have ih : i.val.val < h := by
    rw [inFind]
    exact (Nat.find_min' some (show Hit k0.val.val from ⟨hH k0,rfl,kNZ⟩)).trans_lt k0.property.2
  have before (k : I) (lt : k.val.val < i.val.val) : Z k=0 := by
    by_contra nk
    exact Nat.not_lt_of_ge (Nat.find_min' some (show Hit k.val.val from ⟨k,rfl,nk⟩)) (inFind ▸ lt)
  have F_le_i : F ≤ i.val.val := by
    by_contra! lt
    exact i₀ (fzero ⟨i.val,i.property.1,lt⟩)
  have p_lt : (hF p).val.val < i.val.val := p.property.2.trans_le F_le_i
  let a := B i i
  let A := RatFunc.C (x i)-RatFunc.C a*X
  let N := RatFunc.C (γ i)*X-RatFunc.C (δ i)
  have bOnly : (∑ k, B i k • Z k)=a • Z i := by
    apply Finset.sum_eq_single i
    · intro k _ ne
      rcases lt_or_gt_of_ne (fun eq => ne (Subtype.ext (Fin.ext eq))) with lt | gt
      · rw [before k lt,smul_zero]
      · rw [show B i k=0 from tri _ _ gt,zero_smul]
    · simp
  have clocks : rationalRowShift G (Z i)=x i • Z i+δ i • l := (eqs i).1
  have pr : rationalRowShift G (Z i)=X • (a • Z i+γ i • l) := by
    have q := (eqs i).2
    change rationalRowShift G (Z i)=X • ((∑ k, B i k • Z k)+γ i • l) at q
    rwa [bOnly] at q
  have linear : A • Z i=N • l := by
    funext k
    have u := congrFun (clocks.symm.trans pr) k
    simp only [Pi.add_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul,smul_eq_mul] at u ⊢
    change (RatFunc.C (x i)-RatFunc.C a*X)*Z i k=(RatFunc.C (γ i)*X-RatFunc.C (δ i))*l k
    calc
      _ = (RatFunc.C (x i)*Z i k+RatFunc.C (δ i)*l k)-
          X*(RatFunc.C a*Z i k)-RatFunc.C (δ i)*l k := by ring
      _ = _ := by rw [u]; ring
  obtain ⟨Δ,α,f,f₀,lf,zf,Sf⟩ := rational_adjusted_affine_pair G rationalUnit regG l (Z i)
    regL resL i₀ (x i) a (γ i) (δ i) linear clocks
  exact ⟨w,hw,wX,hwX,wB,hwB,hF p,i,l,f,hp,p_lt,ih,f₀,before,eqs,Δ,α,lf,zf,Sf⟩

theorem ResidualBand.first_deficient_first_adjusted_affine_pair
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
    ∃ w∈P.W, ∃ wX∈P.W, ∃ wB∈P.W, ∃ (p i : I) (l f : β → RatFunc K),
      w p.val≠0 ∧ p.val.val < i.val.val ∧ i.val.val < h ∧ f≠0 ∧
      let Z := U-vecMulVec (τ ∘ (fun k : I => w k.val)) l
      let B := P.primitiveMatrix.submatrix (Subtype.val : I → Fin (d+1)) Subtype.val
      let X : RatFunc K := RatFunc.X
      let δ : I → K := fun k => x k*w k.val-wX k.val
      let γ : I → K := fun k => (B *ᵥ (fun k : I => w k.val)) k-wB k.val
      let a := B i i
      let A := RatFunc.C (x i)-RatFunc.C a*X
      let N := RatFunc.C (γ i)*X-RatFunc.C (δ i)
      let Δ := x i*γ i-a*δ i
      (∀ k, k.val.val < i.val.val → Z k=0) ∧ (∀ k,
        rationalRowShift G (Z k)=x k • Z k+δ k • l ∧
        rationalRowShift G (Z k)=X • ((∑ j, B k j • Z j)+γ k • l)) ∧
      Δ≠0 ∧ γ i≠0 ∧ l=A • f ∧ Z i=N • f ∧
      parameterShift (1:K) N • rationalRowShift G f=(X*RatFunc.C Δ) • f := by
  exact P.first_deficient_first_adjusted_affine_pair_of_two origin top tri (by omega : 2≤g) near units endUnit

end RKResearch.Certified.Graded.Chronological
