module

public import RKCert.ReviewedNative.Chronological.AnchoredFullMinorExit
public import RKCert.ReviewedNative.Chronological.RationalMinorSelection
import Lean.Elab.Tactic.Omega

public section

/-! # A nonzero rational chain at the first-deficient terminal prefix

This is nontriviality of the guarded chain kernel over the rational
function field. It does not choose a moving basis or prove a stable
invertible transfer, which need additional arguments. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial

/-- Over the rational function field the actual first-deficient chain
is singular in its full column set, after guarding the initial state
by any complement of the common primitive/clock kernel. -/
theorem ResidualBand.first_deficient_rational_kernel
    {K κ η : Type*} [Field K] {d g : ℕ}
    [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    let t := g-finrank K H
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    IsCompl G.ker H →
    let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ) (L.toLinearMap.comp T)
      (L.toLinearMap.comp B) G
    1 ≤ finrank (RatFunc K) (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker := by
  classical
  intro T₀ C₀ e c I W B T H t short split A
  let Q := L.toLinearMap.comp W.mkQ
  have ontoQ : Function.Surjective Q := L.surjective.comp W.mkQ_surjective
  apply Nat.pos_of_ne_zero
  intro zero
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
  let seed : (Fin t × κ ⊕ η) ↪ ChainPencilRow t κ η := ⟨Sum.inr,Sum.inr_injective⟩
  have deg (i j) : (A (seed i) j).natDegree ≤ 0 := by
    have q := shiftedChainPencil_affine Q (L.toLinearMap.comp T) (L.toLinearMap.comp B) G (seed i) j
    have off : seed i ∉ shiftedChainVariableRows (t := t) (κ := κ) (η := η) := by
      intro mem
      obtain ⟨_,_,eq⟩ := Finset.mem_map.mp mem
      cases eq
    simpa only [off,ite_false] using q
  have onto := shiftedChainPencil_constant_onto Q (L.toLinearMap.comp T) (L.toLinearMap.comp B) G
    (t := t) 0 ontoQ ontoG
  obtain ⟨rows,retain,nz⟩ := exists_polynomial_minor_retaining_constant_rows A seed deg onto inj
  exact nz (P.first_deficient_full_minor_zero anchor origin units top tri large near G L
    short split rows (Equiv.refl _) retain)

end RKResearch.Certified.Graded.Chronological
