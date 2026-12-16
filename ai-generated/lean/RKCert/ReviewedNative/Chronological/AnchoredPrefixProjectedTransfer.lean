module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixProjection
public import RKCert.ReviewedNative.Chronological.RationalTransferRestriction

public section

/-! # Actual whole-prefix rational transfer after deleting the lost error -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ] [Fintype β]
  {d g c : ℕ}

/-- The original prefix rational transfer survives pivot projection
with exactly the same G and the same output chart. The primitive
equation is exact; the only changed term is the clock correction,
which is the lost error's clock read times the removed pivot row. -/
theorem ResidualBand.anchored_prefix_projected_transfer_of_invisible
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (start : 0<c) (last : c≤d+1)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) c)
    (invisible : w∈annih (rowGraph P.bandTransport.vecMulLinear 0 c))
    (chart : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
    (a : K) (z : RatFunc K) (U : Matrix (PhysicalPrefix (d+1) c) β (RatFunc K))
    (G : Matrix β β (RatFunc K)) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let Q := (chart.toLinearMap.comp W.mkQ).toMatrix'
    let D := (chart.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (chart.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    T.map τ * U = z • (D.map τ * U) →
    Q.map τ * U.map (parameterShift a) * G = T.map τ * U →
    let u : I → K := fun i => w i.val
    u p≠0 →
    let J := {i : I // i≠p}
    let π := deleteAlong u p
    let ι := insertWithout (K := K) p
    let W' := W.map π
    let M : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let X := LinearMap.mulLeft K (fun i : I => P.x i.val)
    let B' := (π.comp M.mulVecLin).comp ι
    let X' := LinearMap.mulLeft K (fun i : J => P.x i.val.val)
    let readPivot := (u p)⁻¹ • (LinearMap.proj p : (I → K) →ₗ[K] K)
    let delta := W'.mkQ (π (X u))
    let V := π.toMatrix'.map τ * U
    ∃ χ : ((J → K) ⧸ W') ≃ₗ[K] (κ → K),
      let Q' := (χ.toLinearMap.comp W'.mkQ).toMatrix'
      let D' := (χ.toLinearMap.comp (W'.mkQ.comp B')).toMatrix'
      let T' := (χ.toLinearMap.comp (W'.mkQ.comp X')).toMatrix'
      let C := (χ.toLinearMap.comp (readPivot.smulRight delta)).toMatrix'
      T'.map τ * V + C.map τ * U = z • (D'.map τ * V) ∧
      Q'.map τ * V.map (parameterShift a) * G = T'.map τ * V + C.map τ * U := by
  intro I W Q D T τ pencil transfer u nz J π ι W' M X B' X' readPivot delta V
  have hProj : ∃ L : ((I → K) ⧸ W) ≃ₗ[K] ((J → K) ⧸ W'),
      L.toLinearMap.comp W.mkQ=W'.mkQ.comp π ∧
      L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)=(W'.mkQ.comp B').comp π ∧
      L.toLinearMap.comp (prefixClock P.x P.W c)=
        (W'.mkQ.comp X').comp π+readPivot.smulRight delta :=
    P.anchored_prefix_projection_of_invisible origin top tri start last w hw p invisible nz
  obtain ⟨L,hQ,hD,hT⟩ := hProj
  let χ : ((J → K) ⧸ W') ≃ₗ[K] (κ → K) := L.symm.trans chart
  let Q' := (χ.toLinearMap.comp W'.mkQ).toMatrix'
  let D' := (χ.toLinearMap.comp (W'.mkQ.comp B')).toMatrix'
  let T' := (χ.toLinearMap.comp (W'.mkQ.comp X')).toMatrix'
  let C := (χ.toLinearMap.comp (readPivot.smulRight delta)).toMatrix'
  have glue (A : (I → K) →ₗ[K] ((I → K) ⧸ W))
      (A' : (I → K) →ₗ[K] ((J → K) ⧸ W'))
      (eq : L.toLinearMap.comp A = A') :
      χ.toLinearMap.comp A' = chart.toLinearMap.comp A := by
    apply LinearMap.ext
    intro v
    change chart (L.symm (A' v)) = chart (A v)
    calc
      _ = chart (L.symm (L (A v))) :=
        congrArg (fun y => chart (L.symm y)) (LinearMap.congr_fun eq v).symm
      _ = _ := congrArg chart (L.symm_apply_apply (A v))
  have obs : Q' * π.toMatrix' = (1 : Matrix κ κ K) * Q := by
    change (χ.toLinearMap.comp W'.mkQ).toMatrix' * π.toMatrix' = _
    rw [Matrix.one_mul,← LinearMap.toMatrix'_comp]
    apply congrArg LinearMap.toMatrix'
    rw [LinearMap.comp_assoc]
    exact glue _ _ hQ
  have prim : D' * π.toMatrix' = (1 : Matrix κ κ K) * D := by
    change (χ.toLinearMap.comp (W'.mkQ.comp B')).toMatrix' * π.toMatrix' = _
    rw [Matrix.one_mul,← LinearMap.toMatrix'_comp]
    apply congrArg LinearMap.toMatrix'
    rw [LinearMap.comp_assoc]
    exact glue _ _ hD
  have clock : T' * π.toMatrix' + C = (1 : Matrix κ κ K) * T := by
    change (χ.toLinearMap.comp (W'.mkQ.comp X')).toMatrix' * π.toMatrix' +
      (χ.toLinearMap.comp (readPivot.smulRight delta)).toMatrix' = _
    rw [Matrix.one_mul,← LinearMap.toMatrix'_comp,← map_add]
    apply congrArg LinearMap.toMatrix'
    rw [LinearMap.comp_assoc,← LinearMap.comp_add]
    exact glue _ _ hT
  exact ⟨χ,rationalTransfer_restrict_with_correction Q T D Q' T' D' π.toMatrix' 1 C
    obs clock prim a z U G pencil transfer⟩

end RKResearch.Certified.Graded.Chronological
