module

public import RKCert.ReviewedNative.Chronological.AnchoredPostTerminalNoDeletion
public import RKCert.ReviewedNative.Chronological.AnchoredAdjustedLineEquations
import RKCert.ReviewedNative.Chronological.ScalarEndpointProfile
import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Elab.Tactic.Omega

public section

/-! # Polynomial continuation in the actual shorter no-deletion bank -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 1600000

/-- The unchanged paid terminal cut supplies the same primitive polynomial profile across all three preceding allocations. -/
theorem ResidualBand.anchored_post_terminal_primitive_polynomial_profile
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        (finrank K (prefixErrors P.W b)=g-1 → ∃ bc : b≤c,
          U.submatrix (physicalPrefixInclusion bc) id=0) ∧
        Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) ∧
        r=1 ∧
        (let A := shiftedChainPencil (t := t) Q' T' D' J
         finrank (RatFunc K) (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker=1) ∧
        let ρ := algebraMap K[X] (RatFunc K)
        ∃ (p : I → K[X]) (f : Fin r → RatFunc K) (i₀ i₁ : I) (a₀ a₁ b₀ b₁ μ ε : K),
          i₀.val.val < i₁.val.val ∧ i₁.val.val < h ∧ f≠0 ∧ μ≠0 ∧
          U=vecMulVec (ρ ∘ p) f ∧
          p i₀=C a₀+C a₁*X ∧ p i₁=C b₀+C b₁*X ∧ a₀*b₁-a₁*b₀≠0 ∧
          (∃ u : I → K[X], ∑ i, u i*p i=1) ∧
          ρ (X+C ε) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  classical
  intro T₀ C₀ Y e b h c hc short cut I W D T H hdim t L Q' D' T' τ
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,sep,
      F,Fh,rankF,_,w,hw,p,p0,line,eigen,⟨wX,hwX,xEq⟩,primF⟩ :=
    P.anchored_post_terminal_first_visible_line anchor origin units endUnit top tri large width
      short cut
  have rankC : finrank K W=g := by
    refine le_antisymm ((Submodule.finrank_map_le _ _).trans P.rank) ?_
    rw [← rankF]
    exact prefixErrors_finrank_mono P.W (Fh.trans hc)
  have penCol : T'.toMatrix'.map τ*U=(RatFunc.X : RatFunc K) • (D'.toMatrix'.map τ*U) := by
    simpa only [map_zero,add_zero] using
      (rationalPencil_columns_iff_matrix T'.toMatrix' D'.toMatrix' 0 U).mp pen
  let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
  let l : Fin r → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
  obtain ⟨_,z,_,paired⟩ := eigen
  have residue : (infinityResidue ∘ l)≠0 := by
    intro z₀
    apply paired
    change (infinityResidue ∘ l) ⬝ᵥ z=0
    rw [z₀,zero_dotProduct]
  obtain ⟨w₁,_,w₂,_,w₃,_,i₀,i₁,l,f,hp,lt,ih,f₀,before,eqs,Δ,γ,aff₀,aff₁,shift⟩ :=
    physicalPrefix_first_adjusted_affine_pair_of_visible_line Fh hc P.primitiveMatrix
      tri P.x P.W L U G w hw wX hwX p p0 (rankF.trans rankC.symm) sep
      penCol trans regU regG unit line residue xEq primF
  obtain ⟨R,a₀,a₁,b₀,b₁,μ,ε,μ₀,outer,affP,affI,independent,scalar⟩ :=
    physicalPrefix_polynomial_profile_of_adjusted_pair P.primitiveMatrix tri P.x U G unit
      w₁ w₂ w₃ i₀ i₁ l f hp lt f₀ before eqs Δ γ aff₀ aff₁ shift
  have one : r=1 := by
    have k := Matrix.rank_vecMulVec_le (algebraMap K[X] (RatFunc K) ∘ R) f
    rw [← outer,Matrix.rank,LinearMap.finrank_range_of_inj full,finrank_fintype_fun_eq_card,
      Fintype.card_fin] at k
    exact le_antisymm k pos
  obtain ⟨V,rng,last⟩ := chain
  let σ := (parameterShift (t:K)).toRingHom
  let read := rows.trans (physicalPrefixInclusion hc)
  have idEnd : V.submatrix (fun j => (Fin.last t,read j)) id=1 := by
    have e := congrArg (fun A : Matrix I (Fin r) (RatFunc K) => A.submatrix read id) last
    rw [Matrix.submatrix_map,pivot] at e
    exact e.trans (map_one σ.mapMatrix)
  have fullV : Function.Injective V.mulVecLin := by
    intro u v uv
    have e : (V.submatrix (fun j => (Fin.last t,read j)) id).mulVecLin u=
        (V.submatrix (fun j => (Fin.last t,read j)) id).mulVecLin v := by
      funext j
      exact congrFun uv (Fin.last t,read j)
    rwa [idEnd,Matrix.mulVecLin_one,LinearMap.id_apply,LinearMap.id_apply] at e
  have rankChain : finrank (RatFunc K) (LinearMap.range V.mulVecLin)=1 := by
    rw [LinearMap.finrank_range_of_inj fullV,finrank_fintype_fun_eq_card,Fintype.card_fin,one]
  have kerRank :=
    (congrArg (fun S : Submodule (RatFunc K) ((Fin (t+1) × I) → RatFunc K) =>
      finrank (RatFunc K) S) rng).symm.trans rankChain
  have bezout := polynomial_profile_bezout_of_affine_pair R i₀ i₁ a₀ a₁ b₀ b₁ affP affI independent
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,⟨V,rng,last⟩,zero,sep,
    one,kerRank,R,f,i₀,i₁,a₀,a₁,b₀,b₁,μ,ε,lt,ih,f₀,μ₀,outer,affP,affI,independent,bezout,scalar⟩

/-- The actual shorter bank with preceding head rank g−1 has the
same primitive polynomial profile in the no-deletion and late-pivot
cases, using its actual first full-visible line on the same plane. -/
theorem ResidualBand.anchored_post_terminal_low_head_rank_primitive_polynomial_profile
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let a := e (g-2)+1
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W a)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        (finrank K (prefixErrors P.W b)=g-1 → ∃ bc : b≤c,
          U.submatrix (physicalPrefixInclusion bc) id=0) ∧
        Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) ∧
        r=1 ∧
        (let A := shiftedChainPencil (t := t) Q' T' D' J
         finrank (RatFunc K) (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker=1) ∧
        let ρ := algebraMap K[X] (RatFunc K)
        ∃ (p : I → K[X]) (f : Fin r → RatFunc K) (i₀ i₁ : I) (a₀ a₁ b₀ b₁ μ ε : K),
          i₀.val.val < i₁.val.val ∧ i₁.val.val < h ∧ f≠0 ∧ μ≠0 ∧
          U=vecMulVec (ρ ∘ p) f ∧
          p i₀=C a₀+C a₁*X ∧ p i₁=C b₀+C b₁*X ∧ a₀*b₁-a₁*b₀≠0 ∧
          (∃ u : I → K[X], ∑ i, u i*p i=1) ∧
          ρ (X+C ε) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  intro T₀ C₀ Y e a b h c hc short cut _
  exact P.anchored_post_terminal_primitive_polynomial_profile anchor origin units endUnit top tri large width short cut

/-- In the post-terminal debit with no deletion, the original guarded
normalized plane has a primitive polynomial left profile and an exact
scalar right transfer. Two actual affine rows certify the Bézout read;
the entire guarded pencil kernel is one-dimensional. This does not
identify the scalar denominator shift with the top polynomial degree. -/
theorem ResidualBand.anchored_post_terminal_no_deletion_primitive_polynomial_profile
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W b)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        (∃ bc : b≤c, U.submatrix (physicalPrefixInclusion bc) id=0) ∧
        Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) ∧
        r=1 ∧
        (let A := shiftedChainPencil (t := t) Q' T' D' J
         finrank (RatFunc K) (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker=1) ∧
        let ρ := algebraMap K[X] (RatFunc K)
        ∃ (p : I → K[X]) (f : Fin r → RatFunc K) (i₀ i₁ : I) (a₀ a₁ b₀ b₁ μ ε : K),
          i₀.val.val < i₁.val.val ∧ i₁.val.val < h ∧ f≠0 ∧ μ≠0 ∧
          U=vecMulVec (ρ ∘ p) f ∧
          p i₀=C a₀+C a₁*X ∧ p i₁=C b₀+C b₁*X ∧ a₀*b₁-a₁*b₀≠0 ∧
          (∃ u : I → K[X], ∑ i, u i*p i=1) ∧
          ρ (X+C ε) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  intro T₀ C₀ Y e b h c hc short cut rankB I W D T H hdim t L Q' D' T' τ
  have rankA := P.anchored_post_terminal_head_rank_if_no_deletion origin top tri (by omega) short cut rankB
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,sep,rest⟩ :=
    P.anchored_post_terminal_low_head_rank_primitive_polynomial_profile anchor origin units endUnit top tri large width short cut rankA
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero rankB,sep,rest⟩

end RKResearch.Certified.Graded.Chronological
