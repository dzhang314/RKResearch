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
  let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let v : I → K := fun k => w k.val
  let Z := U-vecMulVec (τ ∘ v) l
  let δ : I → K := fun k => x k*v k-wX k.val
  let γ : I → K := fun k => (B *ᵥ v) k-wB k.val
  let a := B i i
  let s := C (x i)-C a*X
  let t := C (γ i)*X-C (δ i)
  let Δ := x i*γ i-a*δ i
  let μ := Δ/γ i
  let ε := 1-δ i/γ i
  have μ₀ : μ≠0 := div_ne_zero Δ₀ γ₀
  have sMap : ρ s=RatFunc.C (x i)-RatFunc.C a*RatFunc.X := by
    change (algebraMap K[X] (RatFunc K)) (C (x i)-C a*X)=_
    rw [map_sub,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C]
    rfl
  have tMap : ρ t=RatFunc.C (γ i)*RatFunc.X-RatFunc.C (δ i) := by
    change (algebraMap K[X] (RatFunc K)) (C (γ i)*X-C (δ i))=_
    rw [map_sub,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C]
    rfl
  have ls : l=ρ s • f := by rw [sMap]; exact line
  have scalar := rational_affine_pair_scalar_monic G f (γ i) (δ i) Δ γ₀ shifted
  have sep : Function.Injective (fun k : I => k.val.val) := fun _ _ e => Subtype.ext (Fin.ext e)
  have eqs' : ∀ k, rationalRowShift G (Z k)=x k • Z k+δ k • (ρ s • f) ∧
      rationalRowShift G (Z k)=(RatFunc.X : RatFunc K) • ((∑ j, B k j • Z j)+γ k • (ρ s • f)) := by
    intro k
    rw [← ls]
    exact eqs k
  obtain ⟨z,ez⟩ := causal_rational_polynomial_profile (fun k : I => k.val.val) sep B
    (fun k j h => tri k.val j.val h) x δ γ Z G isUnitG f f₀ s μ ε μ₀ scalar eqs'
  let r : I → K[X] := fun k => C (v k)*s+z k
  have uprofile : U=vecMulVec (ρ ∘ r) f := by
    ext k j
    have e := congrFun (ez k) j
    change U k j-τ (v k)*l j=ρ (z k)*f j at e
    have a := congrFun ls j
    change l j=ρ s*f j at a
    change U k j=ρ (C (v k)*s+z k)*f j
    have coeff : ρ (C (v k))=τ (v k) := RatFunc.algebraMap_C (v k)
    rw [map_add,map_mul,coeff]
    rw [a] at e
    exact (sub_eq_iff_eq_add.mp e).trans (by ring)
  have unique {a b : K[X]} (same : ρ a • f=ρ b • f) : a=b := by
    obtain ⟨j,j₀⟩ : ∃ j, f j≠0 := by
      by_contra! no
      exact f₀ (funext no)
    apply FaithfulSMul.algebraMap_injective K[X] (RatFunc K)
    exact mul_right_cancel₀ j₀ (congrFun same j)
  have zp : z p=0 := by
    apply unique
    have h : Z p=0 := before p pi
    rw [← ez p,h,map_zero,zero_smul]
  have zi : z i=t := by
    apply unique
    rw [← ez i,tMap]
    exact adjust
  let a₀ := v p*x i
  let a₁ := -(v p*a)
  let b₀ := v i*x i-δ i
  let b₁ := γ i-v i*a
  refine ⟨r,f,p,i,a₀,a₁,b₀,b₁,μ,ε,pi,ih,f₀,μ₀,uprofile,?_,?_,?_,scalar⟩
  · dsimp only [r,a₀,a₁,s]
    rw [zp,add_zero,map_neg,map_mul,map_mul]
    ring
  · dsimp only [r,b₀,b₁,s]
    rw [zi]
    dsimp only [t]
    simp only [map_mul,map_sub]
    ring
  · have eq : a₀*b₁-a₁*b₀=v p*Δ := by dsimp only [a₀,a₁,b₀,b₁,Δ]; ring
    rw [eq]
    exact mul_ne_zero hp Δ₀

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
