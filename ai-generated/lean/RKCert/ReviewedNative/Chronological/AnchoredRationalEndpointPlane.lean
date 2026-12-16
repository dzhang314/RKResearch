module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalTransfer
public import RKCert.ReviewedNative.Chronological.RationalChainMovingPlane

public section

/-! # The actual guarded-chain endpoint is the translated moving plane -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial

private theorem chart_read_ker {K ι κ V : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] (L : V ≃ₗ[K] (κ → K)) (A : (ι → K) →ₗ[K] V) :
    (L.toLinearMap.comp A).toMatrix'.mulVecLin.ker = A.ker := by
  have eq : (L.toLinearMap.comp A).toMatrix'.mulVecLin = L.toLinearMap.comp A :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec (L.toLinearMap.comp A) v
  rw [eq, LinearMap.ker_comp_of_ker_eq_bot A (LinearMap.ker_eq_bot.mpr L.injective)]

/-- Choose the actual first-deficient invertible plane with the
additional certificate that the *whole* guarded chain kernel
projects onto its translate, by literal final-state coordinates. -/
theorem ResidualBand.first_deficient_moving_plane_with_final_equiv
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
      let Q' := L.toLinearMap.comp W.mkQ
      let B' := L.toLinearMap.comp D
      let C' := L.toLinearMap.comp T
      let A := shiftedChainPencil (t := t) Q' C' B' G
      let E := (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker
      ∃ R : Submodule (RatFunc K) (I → RatFunc K),
        R ≠ ⊥ ∧ R ≤ rationalPencilKernel C'.toMatrix' B'.toMatrix' 0 ∧
        Disjoint ((rationalRead B'.toMatrix').ker ⊓ (rationalRead C'.toMatrix').ker) R ∧
        (∃ move : R ≃ₗ[RatFunc K] R.map (parameterShiftVec I (1:K)),
          ∀ v : R, rationalRead Q'.toMatrix' (move v) = rationalRead C'.toMatrix' v) ∧
        ∃ last : E ≃ₗ[RatFunc K] R.map (parameterShiftVec I (t:K)),
          ∀ v : E, (last v : I → RatFunc K) = fun j => v.val (Fin.last t,j) := by
  classical
  intro T₀ C₀ e c I W D T H t short split Q' B' C' A E
  have large' : 2≤g := Nat.le_trans (by decide : 2≤3) large
  obtain ⟨r,primitive,step,_,live⟩ :=
    P.first_deficient_rational_live_head anchor origin units top tri large near G ontoG L short split
  obtain ⟨no_pred,dead_dim⟩ :=
    P.first_deficient_rational_no_predecessor tri origin top large' near L 0 short
  have dim := P.first_deficient_rational_pencil_finrank tri origin top large' near L short
  have kdim := (P.first_deficient_prefix_kernel tri origin top large' near short).2
  change finrank K D.ker = g at kdim
  have hk : finrank K H ≤ g :=
    (Submodule.finrank_mono (inf_le_left : H ≤ D.ker)).trans_eq kdim
  let u (i : ℕ) := if h : i < t+1 then r ⟨i,h⟩ else 0
  have prim (i : ℕ) (hi : i ≤ t) :
      u i ∈ rationalPencilKernel C'.toMatrix' B'.toMatrix' (i:K) := by
    simpa only [u,dite_eq_left (Nat.lt_succ_of_le hi)] using primitive ⟨i,Nat.lt_succ_of_le hi⟩
  have move (i : ℕ) (hi : i < t) :
      rationalRead Q'.toMatrix' (u (i+1)) = rationalRead C'.toMatrix' (u i) := by
    let j : Fin t := ⟨i,hi⟩
    have next : u (i+1) = r j.succ := by
      simp only [u,dite_eq_left (Nat.succ_lt_succ hi)]
      exact congrArg r (Fin.ext rfl)
    have now : u i = r j.castSucc := by
      simp only [u,dite_eq_left (Nat.lt_succ_of_lt hi)]
      exact congrArg r (Fin.ext rfl)
    rw [next,now]
    exact step j
  have live' : u 0 ∉ (rationalRead B'.toMatrix').ker ⊓ (rationalRead C'.toMatrix').ker := by
    have eq : u 0 = r 0 := dite_eq_left (Nat.zero_lt_succ t)
    rw [eq]
    exact live
  have vis : Disjoint B'.ker Q'.ker := by
    have zero : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr L.injective
    change Disjoint (L.toLinearMap.comp D).ker (L.toLinearMap.comp W.mkQ).ker
    rw [LinearMap.ker_comp_of_ker_eq_bot D zero, LinearMap.ker_comp_of_ker_eq_bot W.mkQ zero,
      Submodule.ker_mkQ]
    exact (P.first_deficient_prefix_pencil tri origin top large' near short).2.1
  have guard : IsCompl (rationalRead G.toMatrix').ker
      ((rationalRead B'.toMatrix').ker ⊓ (rationalRead C'.toMatrix').ker) := by
    apply rationalRead_guard_complement
    have guard_eq : G.toMatrix'.mulVecLin = G := LinearMap.ext fun x => LinearMap.toMatrix'_mulVec G x
    change IsCompl G.toMatrix'.mulVecLin.ker ((L.toLinearMap.comp D).toMatrix'.mulVecLin.ker ⊓
      (L.toLinearMap.comp T).toMatrix'.mulVecLin.ker)
    rw [guard_eq, chart_read_ker, chart_read_ker]
    exact split
  apply rationalPencil_moving_plane_with_final_equiv Q' C' B' G u prim move vis live' _ no_pred guard
  rw [dead_dim, Nat.add_sub_of_le hk]
  exact dim

end RKResearch.Certified.Graded.Chronological
