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
  have endC : c≤d+1 := by
    have ng : g*g≤2*g*g := Nat.mul_le_mul_right g (by omega : g≤2*g)
    exact (Nat.add_le_add_right ng _).trans near
  have posC : 0<c := (lt_trans p.property.1 p.property.2).trans_le (Fh.trans hc)
  have rankC : finrank K (prefixErrors P.W c)=g :=
    ((P.anchored_prefix_primitive_duality origin top tri posC endC).2.1).symm.trans
      (P.first_deficient_prefix_kernel tri origin top lg near short).2
  have sep := P.first_deficient_prefix_primitive_detects_errors tri origin top lg near
    (le_refl h) short
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
  let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
  obtain ⟨ξ,z,_,res⟩ := eigen
  have resL : (infinityResidue ∘ l)≠0 := by
    intro zero
    apply res
    change (infinityResidue ∘ l) ⬝ᵥ z=0
    rw [zero,zero_dotProduct]
  exact physicalPrefix_first_adjusted_affine_pair_of_visible_line Fh hc P.primitiveMatrix tri
    P.x P.W L U G w hw wX hwX p hp (rankF.trans rankC.symm) sep penCol tr
      regHead regG rationalUnit line resL xEq primF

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
