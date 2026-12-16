module

public import RKCert.ReviewedNative.Chronological.AnchoredFirstAdjustedAffinePair
public import RKCert.ReviewedNative.Chronological.RationalCausalPolynomialProfile
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual normalized first-deficient terminal profile -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

variable {K : Type*} [Field K]

set_option maxHeartbeats 2000000

/-- All literal rows of the same guarded normalized transfer have
one polynomial left profile. The original pivot and first adjusted
row are independent affine *physical* coordinates of the profile;
the rational right row retains the exact monic-denominator shift. -/
theorem ResidualBand.first_deficient_polynomial_profile_of_two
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
    let ρ := algebraMap K[X] (RatFunc K)
    ∃ (r : I → K[X]) (f : β → RatFunc K) (p i : I) (a₀ a₁ b₀ b₁ μ ε : K),
      p.val.val < i.val.val ∧ i.val.val < h ∧ f≠0 ∧ μ≠0 ∧
      U=vecMulVec (ρ ∘ r) f ∧
      r p=C a₀+C a₁*X ∧ r i=C b₀+C b₁*X ∧ a₀*b₁-a₁*b₀≠0 ∧
      ρ (X+C ε) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  classical
  intro T₀ C₀ e h c hc I x short L U G Q D T τ regHead regG isUnitG pen tr lower shift prim cap
    V₂ V₁ G₀ G₁ injective unit0 law jet ρ
  obtain ⟨w,hw,wX,hwX,wB,hwB,p,i,l,f,hp,pi,ih,f₀,before,eqs,Δ₀,γ₀,line,adjust,shifted⟩ :=
    P.first_deficient_first_adjusted_affine_pair_of_two origin top tri large near units endUnit short L U G
      regHead regG isUnitG pen tr lower shift prim cap injective unit0 law jet
  obtain ⟨r,a₀,a₁,b₀,b₁,μ,ε,μ₀,outer,rp,ri,independent,scalar⟩ :=
    physicalPrefix_polynomial_profile_of_adjusted_pair P.primitiveMatrix tri P.x U G isUnitG
      w wX wB p i l f hp pi f₀ before eqs Δ₀ γ₀ line adjust shifted
  exact ⟨r,f,p,i,a₀,a₁,b₀,b₁,μ,ε,pi,ih,f₀,μ₀,outer,rp,ri,independent,scalar⟩

theorem ResidualBand.first_deficient_polynomial_profile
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
    let ρ := algebraMap K[X] (RatFunc K)
    ∃ (r : I → K[X]) (f : β → RatFunc K) (p i : I) (a₀ a₁ b₀ b₁ μ ε : K),
      p.val.val < i.val.val ∧ i.val.val < h ∧ f≠0 ∧ μ≠0 ∧
      U=vecMulVec (ρ ∘ r) f ∧
      r p=C a₀+C a₁*X ∧ r i=C b₀+C b₁*X ∧ a₀*b₁-a₁*b₀≠0 ∧
      ρ (X+C ε) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  exact P.first_deficient_polynomial_profile_of_two origin top tri (by omega : 2≤g) near units endUnit

end RKResearch.Certified.Graded.Chronological
