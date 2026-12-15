module

public import RKCert.ReviewedNative.Chronological.RationalNoPredecessor
public import RKCert.ReviewedNative.Chronological.AnchoredClockNoPredecessor

public section

/-! # No predecessors for the actual terminal rational pencil -/

namespace RKResearch.Certified.Graded.Chronological

open Module

private theorem matrix_read_eq {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : (ι → K) →ₗ[K] (κ → K)) : A.toMatrix'.mulVecLin = A :=
  LinearMap.ext fun u => LinearMap.toMatrix'_mulVec A u

/-- In the terminal first-deficient pencil, no predecessor can
supply a nonzero common dead state. Both maps live in the same
error quotient coordinates as the finite rational chain. -/
theorem ResidualBand.first_deficient_rational_no_predecessor
    {K κ : Type*} [Field K] [Fintype κ] {d g : ℕ}
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w∈P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2≤g) (near : 2*g*g+5*g ≤ d+1)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K))
    (a : K) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
      let B := (L.toLinearMap.comp D).toMatrix'
      let C := (L.toLinearMap.comp T).toMatrix'
      let H' : Submodule (RatFunc K) (I → RatFunc K) :=
        (rationalRead B).ker ⊓ (rationalRead C).ker
      Disjoint ((rationalPencilKernel C B a).map (rationalRead C)) (H'.map (rationalRead Q)) ∧
        finrank (RatFunc K) H' = finrank K (D.ker ⊓ T.ker : Submodule K (I → K)) := by
  intro T₀ C₀ e c I W D T short Q B C H'
  have qb : Q.mulVecLin = L.toLinearMap.comp W.mkQ := matrix_read_eq _
  have bb : B.mulVecLin = L.toLinearMap.comp D := matrix_read_eq _
  have cb : C.mulVecLin = L.toLinearMap.comp T := matrix_read_eq _
  have kinj : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have qker : Q.mulVecLin.ker = W := by
    rw [qb,LinearMap.ker_comp_of_ker_eq_bot _ kinj,Submodule.ker_mkQ]
  have bker : B.mulVecLin.ker = D.ker := by rw [bb,LinearMap.ker_comp_of_ker_eq_bot _ kinj]
  have cker : C.mulVecLin.ker = T.ker := by rw [cb,LinearMap.ker_comp_of_ker_eq_bot _ kinj]
  have vis : Disjoint B.mulVecLin.ker Q.mulVecLin.ker := by
    rw [bker,qker]
    exact (P.first_deficient_prefix_pencil tri origin top large near short).2.1
  have eq : Disjoint (B.mulVecLin.ker.map C.mulVecLin)
      ((B.mulVecLin.ker ⊓ C.mulVecLin.ker : Submodule K (I → K)).map Q.mulVecLin) := by
    rw [bker,cker,cb,qb,Submodule.map_comp,Submodule.map_comp]
    exact Submodule.disjoint_map L.injective
      (P.first_deficient_clock_no_predecessor tri origin top large near short)
  refine ⟨rationalPencil_disjoint_predecessor Q C B a vis eq,?_⟩
  change finrank (RatFunc K) ((rationalRead B).ker ⊓ (rationalRead C).ker :
    Submodule (RatFunc K) (I → RatFunc K)) = _
  rw [rationalRead_jointKernel_finrank_eq,bker,cker]

end RKResearch.Certified.Graded.Chronological
