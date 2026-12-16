module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalBlockEquation
public import RKCert.ReviewedNative.Chronological.RationalBlockGrowth
import Mathlib.LinearAlgebra.Dimension.Free
import Lean.Elab.Tactic.Omega

public section

/-! # Degree-two growth on the actual proper terminal block -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {n b c d g : ℕ}

/-- A supported, clock-commuting full primitive block raises any
nonnegative attained head degree by at least two, on its own clock
read. The hypotheses concern the physical prefix and its error
quotient; the corrected coupling is not assumed separately. -/
theorem physicalPrefix_full_block_clock_growth {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction bc).ker)
    (support : ∀ w ∈ (prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion bc = 0)
    (z : PhysicalPrefix n c → RatFunc K) :
    let B := M.submatrix (Subtype.val : PhysicalInterval n b c → Fin n) Subtype.val
    let y := fun i : PhysicalInterval n b c => clk i.val
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    B.mulVecLin.ker = LinearMap.range B.mulVecLin →
    (∀ v, B.mulVecLin (y*v) = y*B.mulVecLin v) →
    z ∈ rationalPencilKernel T D 0 →
    ∀ e : ℤ, 0 ≤ e → (∀ i, (z (physicalPrefixInclusion bc i)).intDegree ≤ e) →
      (∃ i, z (physicalPrefixInclusion bc i) ≠ 0 ∧ (z (physicalPrefixInclusion bc i)).intDegree = e) →
    ∃ j, e+1 < (y j • z (physicalIntervalInclusion b0 j)).intDegree := by
  classical
  intro B y D T full comm pen e nn bound peak
  let I := PhysicalPrefix n b
  let J := PhysicalInterval n b c
  let f := physicalIntervalInclusion (n := n) (c := c) b0
  let h := physicalPrefixInclusion (n := n) bc
  let C := diagonal y
  let Λ := (Module.finBasis K ((I → K) ⧸ prefixErrors W b)).equivFun
  let T' := (Λ.toLinearMap.comp (prefixClock clk W b)).toMatrix'
  let D' := (Λ.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
  let B₀ := M.submatrix (fun i : J => i.val) (fun i : I => i.val)
  let B₁ : Matrix I I K := M.submatrix Subtype.val Subtype.val
  let C₁ := diagonal (fun i : I => clk i.val)
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_physicalPrefix_error_lift W bc detect
  let F := E.toMatrix'.submatrix f id
  let A := B₀ - F*B₁
  have nil : B*B = 0 := by
    apply Matrix.toLin'.injective
    change (B*B).mulVecLin = (0 : Matrix J J K).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_zero]
    apply LinearMap.ext
    intro v
    change B.mulVecLin (B.mulVecLin v) = 0
    exact LinearMap.mem_ker.mp (full.ge (LinearMap.mem_range_self B.mulVecLin v))
  have clock : C.mulVecLin = LinearMap.mulLeft K y := by
    apply LinearMap.ext
    intro v
    funext j
    exact Matrix.mulVec_diagonal y v j
  have commute : B*C = C*B := by
    apply Matrix.toLin'.injective
    change (B*C).mulVecLin = (C*B).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,clock]
    exact LinearMap.ext comm
  have chartKer : D'.mulVecLin.ker = (prefixPrimitive M W b).ker := by
    have eq : D'.mulVecLin = Λ.toLinearMap.comp (prefixPrimitive M W b) :=
      LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
    rw [eq,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr Λ.injective)]
  have coupled : Disjoint D'.mulVecLin.ker (B*A).mulVecLin.ker := by
    rw [chartKer]
    exact physicalPrefix_supported_coupling_detect M lower W bc b0 E into sectionOn support full
  have ⟨head,block⟩ :
      z ∘ h ∈ rationalPencilKernel T' D' 0 ∧
        rationalRead C (z ∘ f) - (RatFunc.X : RatFunc K) • rationalRead B (z ∘ f) =
          rationalRead (F*C₁) (z ∘ h) + (RatFunc.X : RatFunc K) • rationalRead A (z ∘ h) :=
    physicalPrefix_rational_block_equation M lower clk W bc b0 L Λ E exactOn z pen
  obtain ⟨j,hj⟩ := affineBlock_grows_two T' D' C B (F*C₁) A nil commute coupled
    0 (z ∘ h) (z ∘ f) head block e nn bound peak
  refine ⟨j,?_⟩
  rwa [rationalRead_diagonal_apply] at hj

private theorem constantColumnCombination_intDegree_le {ι β : Type*} [Fintype β]
    (U : Matrix ι β (RatFunc K)) (a : β → K) (i : ι) {e : ℤ} (nn : 0 ≤ e)
    (bound : ∀ j, (U i j).intDegree ≤ e) :
    (U.mulVecLin (algebraMap K (RatFunc K) ∘ a) i).intDegree ≤ e := by
  let A : Matrix Unit β K := fun _ => a
  have h := rationalRead_intDegree_le A (U i) nn bound ()
  change (∑ j, algebraMap K (RatFunc K) (a j) * U i j).intDegree ≤ e at h
  change (∑ j, U i j * algebraMap K (RatFunc K) (a j)).intDegree ≤ e
  simpa only [mul_comm] using h

/-- A full commuting block pays a quadratic proper-clock row in
every nonzero constant combination of the same normalized basis.
The unit head minor and proper cap are kept as actual coordinates. -/
theorem physicalPrefix_full_block_proper_degree_two
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0<b)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction bc).ker)
    (support : ∀ w∈(prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion bc=0) :
    let B := M.submatrix (Subtype.val : PhysicalInterval n b c → Fin n) Subtype.val
    let y := fun i : PhysicalInterval n b c => clk i.val
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    B.mulVecLin.ker=LinearMap.range B.mulVecLin →
    (∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v) →
    ∀ (U : Matrix (PhysicalPrefix n c) β (RatFunc K))
      (rows : β ↪ PhysicalPrefix n b),
      U.submatrix (rows.trans (physicalPrefixInclusion bc)) id = 1 →
      (∀ i : PhysicalPrefix n b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree ≤ 0) →
      (∀ i, clk i.val ≠ 0 → ∀ j, (U i j).intDegree ≤ 2) →
      (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
      ∀ a : β → K, a ≠ 0 →
      ∃ i : PhysicalPrefix n c, b ≤ i.val.val ∧ clk i.val ≠ 0 ∧
        (U.mulVecLin (algebraMap K (RatFunc K) ∘ a) i).intDegree = 2 := by
  classical
  intro B y D T bker comm U rows piv reg cap pen a nz
  let f := physicalIntervalInclusion (n := n) (c := c) b0
  let τ := algebraMap K (RatFunc K)
  let z := U.mulVecLin (τ ∘ a)
  have state : z ∈ rationalPencilKernel T D 0 :=
    rationalPencil_apply_of_matrix T D 0 U ((rationalPencil_columns_iff_matrix T D 0 U).mp pen) _
  have bound (i : PhysicalPrefix n b) : (z (physicalPrefixInclusion bc i)).intDegree ≤ 0 :=
    constantColumnCombination_intDegree_le U a _ le_rfl (reg i)
  have peak : ∃ i : PhysicalPrefix n b, z (physicalPrefixInclusion bc i) ≠ 0 ∧
      (z (physicalPrefixInclusion bc i)).intDegree = 0 := by
    have existe : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    obtain ⟨j,hj⟩ := existe
    have val : z (physicalPrefixInclusion bc (rows j)) = τ (a j) := by
      change ((U.submatrix (rows.trans (physicalPrefixInclusion bc)) id).mulVecLin (τ ∘ a)) j = _
      rw [piv,Matrix.mulVecLin_one,LinearMap.id_apply]
      rfl
    refine ⟨rows j,?_ ,?_⟩
    · rw [val]
      simpa only [map_zero] using τ.injective.ne hj
    · rw [val]
      change ((algebraMap K (RatFunc K)) (a j)).intDegree = 0
      rw [RatFunc.algebraMap_eq_C]
      exact RatFunc.intDegree_C (a j)
  obtain ⟨j,high⟩ := physicalPrefix_full_block_clock_growth M tri clk W
    bc b0 L detect support z bker comm state 0 le_rfl bound peak
  change 0+1 < ((clk j.val) • z (f j)).intDegree at high
  have proper : clk j.val ≠ 0 := by
    intro h
    rw [h,zero_smul,RatFunc.intDegree_zero] at high
    norm_num at high
  have ze : z (f j) ≠ 0 := by
    intro h
    rw [h,smul_zero,RatFunc.intDegree_zero] at high
    norm_num at high
  have dz := constantColumnCombination_intDegree_le U a (f j) (by decide) (cap (f j) proper)
  have cne : RatFunc.C (clk j.val) ≠ 0 := by
    simpa only [map_zero] using (RatFunc.C_injective (K := K)).ne proper
  rw [RatFunc.smul_eq_C_mul,RatFunc.intDegree_mul cne ze,RatFunc.intDegree_C,zero_add] at high
  have exactDegree : (z (f j)).intDegree = 2 := by
    change (z (f j)).intDegree ≤ 2 at dz
    omega
  exact ⟨f j,j.property.1,proper,exactDegree⟩

/-- The actual terminal plateau has a degree-two proper row in
every nonzero constant combination of normalized basis columns.
The upper bound and the lower growth are both used on the same
physical block. -/
theorem ResidualBand.first_deficient_terminal_proper_degree_two
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let bc : b ≤ c := by dsimp only [b,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    ∀ (U : Matrix (PhysicalPrefix (d+1) c) β (RatFunc K))
      (rows : β ↪ PhysicalPrefix (d+1) b),
      U.submatrix (rows.trans (physicalPrefixInclusion bc)) id = 1 →
      (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree ≤ 0) →
      (∀ i, P.x i.val ≠ 0 → ∀ j, (U i j).intDegree ≤ 2) →
      (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
      ∀ a : β → K, a ≠ 0 →
      ∃ i : PhysicalPrefix (d+1) c, b ≤ i.val.val ∧ P.x i.val ≠ 0 ∧
        (U.mulVecLin (algebraMap K (RatFunc K) ∘ a) i).intDegree = 2 := by
  intro T₀ C₀ e b c bc short D T
  have b0 : 0 < b := by dsimp only [b]; omega
  let f := physicalIntervalInclusion (n := d+1) (c := c) b0
  have detect := P.first_deficient_terminal_errors_visible tri origin top large near short
  obtain ⟨ker,_⟩ := P.first_deficient_prefix_kernel tri origin top large near short
  have support (w) (kw : w∈(prefixPrimitive P.primitiveMatrix P.W c).ker) :
      w ∘ physicalPrefixInclusion bc=0 := by
    obtain ⟨v,_,rfl⟩ := ker ▸ kw
    funext i
    change Function.extend f v 0 (physicalPrefixInclusion bc i)=0
    have away : ¬∃ j, f j=physicalPrefixInclusion bc i := by
      rintro ⟨j,eq⟩
      exact Nat.not_lt.mpr j.property.1
        ((congrArg (fun p : PhysicalPrefix (d+1) c => p.val.val) eq).symm ▸ i.property.2)
    rw [Function.extend_apply' _ _ _ away,Pi.zero_apply]
  obtain ⟨bker,_,comm⟩ := P.first_deficient_columns tri origin top large near short
  exact physicalPrefix_full_block_proper_degree_two P.primitiveMatrix tri P.x P.W bc b0 L
    detect support bker comm

/-- The actual normalization, denominator, and regular errors
can be chosen simultaneously with exact degree-two attainment
on the proper terminal rows in every constant column direction. -/
theorem ResidualBand.first_deficient_regular_transfer_with_degree_two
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
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      IsCompl G.ker H →
      let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
      let B := (L.toLinearMap.comp D).toMatrix'
      let C := (L.toLinearMap.comp T).toMatrix'
      let b := g*g+3*g
      let hbc : b ≤ c := by dsimp [b,c]; omega
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) b),
        0 < r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
        Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hbc)) id = 1 ∧
        (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U ((physicalPrefixInclusion hbc) i) j).intDegree ≤ 0) ∧
        (∀ i j, (M i j).intDegree ≤ 0) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel C B 0) ∧
        ((Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift (1:K))) * M =
          (C.map (algebraMap K (RatFunc K))) * U) ∧
        (∀ (u : I → K) (j : Fin r), ((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j ≠ 0 →
          -(↑(2*g*g+5*g-2) : ℤ) ≤ (((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j).intDegree) ∧
        (∀ i, rationalRowShift M (U i) - P.x i.val • U i ∈ regularRationalRows K (Fin r)) ∧
        (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (P.x i.val • U i) -
          ∑ k, P.primitiveMatrix i.val k.val • U k ∈ regularRationalRows K (Fin r)) ∧
        (∀ i, P.x i.val ≠ 0 → ∀ j, (U i j).intDegree ≤ 2) ∧
        ∀ a : Fin r → K, a ≠ 0 →
          ∃ i : I, b ≤ i.val.val ∧ P.x i.val ≠ 0 ∧
            (U.mulVecLin (algebraMap K (RatFunc K) ∘ a) i).intDegree = 2 := by
  classical
  intro T₀ C₀ e c I W D T H short split Q B C b hbc
  obtain ⟨r,U,M,rows,pos,full,isUnitM,apart,piv,regU,regM,pen,trans,lower,shift,prim,cap⟩ :=
    P.first_deficient_regular_transfer_with_clock_cap anchor origin units top tri large near
      G ontoG L short split
  have grow := P.first_deficient_terminal_proper_degree_two tri origin top (by omega : 2 ≤ g)
    near L short U rows piv regU cap pen
  exact ⟨r,U,M,rows,pos,full,isUnitM,apart,piv,regU,regM,pen,trans,lower,shift,prim,cap,grow⟩

end RKResearch.Certified.Graded.Chronological
