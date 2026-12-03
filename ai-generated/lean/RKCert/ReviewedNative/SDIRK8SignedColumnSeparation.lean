module

public import RKCert.ReviewedNative.SDIRK8SignedCover
public import RKCert.ReviewedNative.SDIRK8CubicShiftedCoordinates
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- A nonzero weighted difference of distinct original axes cannot
simultaneously have scalar clock, zero shifted column, and zero mass.
No comparison of divided weights is involved. -/
theorem columns_separate (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀k,A k k=g) {i j : Fin s} {p q : K} (non : p≠0) (clock : nodes A i=nodes A j)
    (mass : p*b i=q*b j) (col : ∀k,p*edgeMatrix A g k i=q*edgeMatrix A g k j) : i=j := by
  by_contra dif
  let v : Fin s→K:=p • axis i-q • axis j
  have ns : mat (edgeMatrix A g) v=0:=by
    ext k
    change (edgeMatrix A g *ᵥ (p • (Pi.single i (1:K) : Fin s→K)-q • (Pi.single j (1:K) : Fin s→K))) k=0
    simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_single_one,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr (col k)
  have av : mat A v=g • v:=by
    apply sub_eq_zero.mp
    rw [←CubicReads.edge_apply A g v]
    exact ns
  have cv : diag (nodes A) v=nodes A j • v:=by
    dsimp only [v]
    rw [map_sub,map_smul,map_smul,diag_axis,diag_axis,clock,smul_sub]
    ext k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have invisible (k : ℕ) : probe A b k v=0:=by
    dsimp only [v]
    rw [map_sub,map_smul,map_smul,axis_probe,axis_probe,clock]
    change p*(b i*(nodes A j)^k)-q*(b j*(nodes A j)^k)=0
    linear_combination (nodes A j)^k*mass
  have eq:=every_eigenvector_visible o w lo (fun k=>(hd k).trans_ne nz)
    (common_eigen_volterra av cv) invisible
  have h:=congrFun eq i
  exact non (by simpa [v,axis,dif,Ne.symm dif] using h)

end RKResearch.Certified.Graded.RearRead
