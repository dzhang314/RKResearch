module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalChain
public import RKCert.ReviewedNative.Chronological.RationalChainLiveHead
public import RKCert.ReviewedNative.Chronological.RationalChainDecode
import Lean.Elab.Tactic.Omega

public section

/-! # The concrete terminal rational chain starts outside its dead space -/

namespace RKResearch.Certified.Graded.Chronological

open Module

private theorem toMatrix'_ker {K ι ρ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (U : (ι → K) →ₗ[K] (ρ → K)) : U.toMatrix'.mulVecLin.ker = U.ker := by
  have e : U.toMatrix'.mulVecLin = U := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec U v
  rw [e]

/-- Decode the already-certified nonzero rational shifted-chain
kernel, in the same quotient coordinates and with the same head
guard. The chain starts outside the common dead subspace over
the rational function field. -/
theorem ResidualBand.first_deficient_rational_live_head
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0 = 0)
    (origin : ∀ w∈P.W, w 0 = 0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (large : 3≤g) (near : 2*g*g+5*g ≤ d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let t := g - finrank K H
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      IsCompl G.ker H →
      let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
      let B := (L.toLinearMap.comp D).toMatrix'
      let C := (L.toLinearMap.comp T).toMatrix'
      ∃ r : Fin (t+1) → I → RatFunc K,
        (∀ i : Fin (t+1), r i ∈ rationalPencilKernel C B (i.val : K)) ∧
        (∀ i : Fin t, rationalRead Q (r i.succ) = rationalRead C (r i.castSucc)) ∧
        (rationalRead G.toMatrix') (r 0) = 0 ∧
        r 0 ∉ ((rationalRead B).ker ⊓ (rationalRead C).ker :
          Submodule (RatFunc K) (I → RatFunc K)) := by
  classical
  intro T₀ C₀ e c I W D T H t short split Q B C
  let X := L.toLinearMap.comp W.mkQ
  let U := L.toLinearMap.comp D
  let V := L.toLinearMap.comp T
  let A := shiftedChainPencil (t := t) X V U G
  have dim := P.first_deficient_rational_kernel anchor origin units top tri large near G ontoG L short split
  change 1 ≤ finrank (RatFunc K) (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker at dim
  obtain ⟨w,hw,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp dim)
  let r (i : Fin (t+1)) (j : I) := w (i,j)
  have hr : (fun j : Fin (t+1) × I => r j.1 j.2) ∈
      (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker := hw
  obtain ⟨primitive,shift,guard⟩ := (shiftedChainPencil_rational_iff X V U G r).mp hr
  have nonzero : r ≠ 0 := by
    intro zero
    apply nz
    funext j
    exact congrFun (congrFun zero j.1) j.2
  have coordinate_inj : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have init : Disjoint D.ker W := (P.first_deficient_prefix_pencil tri origin top
    (by omega) near short).2.1
  have visible : Disjoint B.mulVecLin.ker Q.mulVecLin.ker := by
    change Disjoint U.toMatrix'.mulVecLin.ker X.toMatrix'.mulVecLin.ker
    rw [toMatrix'_ker,toMatrix'_ker,LinearMap.ker_comp_of_ker_eq_bot D coordinate_inj,
      LinearMap.ker_comp_of_ker_eq_bot W.mkQ coordinate_inj,Submodule.ker_mkQ]
    exact init
  have guard_visible : Disjoint (B.mulVecLin.ker ⊓ C.mulVecLin.ker) G.toMatrix'.mulVecLin.ker := by
    change Disjoint (U.toMatrix'.mulVecLin.ker ⊓ V.toMatrix'.mulVecLin.ker) G.toMatrix'.mulVecLin.ker
    rw [toMatrix'_ker,toMatrix'_ker,toMatrix'_ker,LinearMap.ker_comp_of_ker_eq_bot D coordinate_inj,
      LinearMap.ker_comp_of_ker_eq_bot T coordinate_inj]
    exact split.disjoint.symm
  exact ⟨r,primitive,shift,guard,rational_chain_head_live Q C B G.toMatrix' visible
    guard_visible r primitive shift guard nonzero⟩

end RKResearch.Certified.Graded.Chronological
