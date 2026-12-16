module

public import RKCert.ReviewedNative.Chronological.AnchoredTerminalRowDegree
public import RKCert.ReviewedNative.Chronological.RationalTerminalErrors
import Lean.Elab.Tactic.Omega

public section

/-! # The actual regular errors and proper-clock cap

A detected primitive head already observes the error space itself.
Thus both normalized rational errors extend from that head to the
full terminal prefix, where they imply the proper-clock cap. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Reverse

variable {K : Type*} [Field K] {d g n : ℕ}

/-- If the primitive head detects all errors, their head coordinates
already detect them. This uses actual lower-triangular causality. -/
theorem ResidualBand.prefixErrors_disjoint_restriction_of_head_read
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) {b c : ℕ} (bc : b ≤ c)
    (read : ∀ w ∈ P.W, (∀ v ∈ rowPrefix K (d+1) b ⊓ annih P.primitiveSpace,
      row v (P.primitiveMatrix.mulVecLin w) = 0) → w = 0) :
    Disjoint (prefixErrors P.W c) (physicalPrefixRestriction bc).ker := by
  classical
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨w,hw,rfl⟩ hz
  have headZero (j : Fin (d+1)) (hj : j.val < b) : w j = 0 := by
    by_cases jz : j = 0
    · rw [jz,origin w hw]
    · let i : PhysicalPrefix (d+1) b :=
        ⟨j,Nat.pos_of_ne_zero (fun eq => jz (Fin.ext eq)),hj⟩
      exact congrFun (LinearMap.mem_ker.mp hz) i
  have primitiveZero (i : Fin (d+1)) (hi : i.val < b) : (P.primitiveMatrix.mulVecLin w) i = 0 := by
    change ∑ j, P.B i j * w j = 0
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j.val < b
    · rw [headZero j hj,mul_zero]
    · rw [tri i j (hi.trans_le (Nat.le_of_not_gt hj)),zero_mul]
  have wz : w = 0 := by
    apply read w hw
    intro v hv
    rw [row_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : i.val < b
    · rw [primitiveZero i hi,mul_zero]
    · rw [mem_rowPrefix.mp hv.1 i hi,zero_mul]
  rw [wz,map_zero]

/-- The actual first-deficient error space is already detected at
the normalizing cut, independently of the terminal transfer. -/
theorem ResidualBand.first_deficient_terminal_errors_visible
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let bc : b ≤ c := by dsimp only [b,c]; omega
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      Disjoint (prefixErrors P.W c) (physicalPrefixRestriction bc).ker := by
  intro T C e b c bc short
  obtain ⟨_,head,_,_,_,read⟩ := P.first_deficient_block tri origin top large near short
  change e g+1 = b at head
  apply P.prefixErrors_disjoint_restriction_of_head_read tri origin bc
  change ∀ w ∈ P.W, (∀ v ∈ rowPrefix K (d+1) (e g+1) ⊓ annih P.primitiveSpace,
    row v (P.primitiveMatrix.mulVecLin w) = 0) → w = 0 at read
  simpa only [head] using read

/-- The quotient chart is applied after the literal physical
primitive and clock, with no change of coordinates on the stages. -/
theorem physicalPrefix_reads_as_products
    {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (clk : Fin n → K) (W : Submodule K (Fin n → K))
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K)) :
    let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let x := fun i : PhysicalPrefix n c => clk i.val
    Q*A = (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix' ∧
    Q*diagonal x = (L.toLinearMap.comp (prefixClock clk W c)).toMatrix' := by
  classical
  intro Q A x
  let R := L.toLinearMap.comp (prefixErrors W c).mkQ
  have qRead : Q.mulVecLin = R := LinearMap.ext fun w => LinearMap.toMatrix'_mulVec R w
  have diag : (diagonal x).mulVecLin = LinearMap.mulLeft K x := by
    apply LinearMap.ext
    intro w
    funext i
    exact Matrix.mulVec_diagonal x w i
  constructor
  · apply Matrix.toLin'.injective
    change (Q*A).mulVecLin =
      (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'.mulVecLin
    rw [Matrix.mulVecLin_mul, qRead]
    exact LinearMap.ext fun v => (LinearMap.toMatrix'_mulVec
      (L.toLinearMap.comp (prefixPrimitive M W c)) v).symm
  · apply Matrix.toLin'.injective
    change (Q*diagonal x).mulVecLin =
      (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'.mulVecLin
    rw [Matrix.mulVecLin_mul, qRead, diag]
    exact LinearMap.ext fun v => (LinearMap.toMatrix'_mulVec
      (L.toLinearMap.comp (prefixClock clk W c)) v).symm

/-- The regular-error and clock-cap theorem in literal physical
coordinates, allowing an arbitrary chart of the terminal quotient. -/
theorem physicalPrefix_errors_and_proper_clock_cap
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] {b c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j = 0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b ≤ c)
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction bc).ker)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (head : ∀ i : PhysicalPrefix n b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree ≤ 0)
    (regG : ∀ i j, (G i j).intDegree ≤ 0) :
    let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let x := fun i : PhysicalPrefix n c => clk i.val
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
      T.map (algebraMap K (RatFunc K)) * U →
    (∀ i, rationalRowShift G (U i) - x i • U i ∈ regularRationalRows K β) ∧
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i) - ∑ k, A i k • U k ∈ regularRationalRows K β) ∧
    ∀ i, x i ≠ 0 → ∀ j, (U i j).intDegree ≤ 2 := by
  classical
  intro Q D T A x pencil transfer
  let R := L.toLinearMap.comp (prefixErrors W c).mkQ
  have qRead : Q.mulVecLin = R := LinearMap.ext fun w => LinearMap.toMatrix'_mulVec R w
  have qKer : Q.mulVecLin.ker = prefixErrors W c := by
    rw [qRead, show R = L.toLinearMap.comp (prefixErrors W c).mkQ from rfl,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr L.injective), Submodule.ker_mkQ]
  have ⟨bRead,cRead⟩ : Q*A=D ∧ Q*diagonal x=T :=
    physicalPrefix_reads_as_products M clk W L
  refine rationalTransfer_errors_and_clock_cap Q A x (physicalPrefixInclusion bc)
    (fun w hw hz => ?_) (fun i j hj => ?_) U G head regG (fun j => ?_) (fun j => ?_)
  · apply Submodule.disjoint_def.mp detect w (qKer ▸ hw)
    exact LinearMap.mem_ker.mpr (funext hz)
  · change M i.val j.val = 0
    apply tri
    apply i.property.2.trans_le
    apply Nat.le_of_not_gt
    intro jb
    exact hj ⟨⟨j.val,j.property.1,jb⟩,Subtype.ext rfl⟩
  · rw [cRead,bRead]
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel T D 0 _).mp (pencil j)
  · rw [cRead]
    funext i
    rw [show (fun k => rationalRowShift G (U k) j) =
        (fun k => (U.map (parameterShift (1:K)) * G) k j) from rfl]
    change (Q.map (algebraMap K (RatFunc K)) * (U.map (parameterShift (1:K)) * G)) i j =
      (T.map (algebraMap K (RatFunc K)) * U) i j
    rw [← Matrix.mul_assoc,transfer]

/-- For the same actual normalized terminal basis that has the
denominator bound, the two error families are regular and every
proper-clock entry has degree at most two. -/
theorem ResidualBand.first_deficient_regular_transfer_with_clock_cap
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
        ∀ i, P.x i.val ≠ 0 → ∀ j, (U i j).intDegree ≤ 2 := by
  classical
  intro T₀ C₀ e c I W D T H short split Q B C b hbc
  obtain ⟨r,U,M,rows,pos,full,isUnitM,apart,piv,regU,regM,pen,trans,lower⟩ :=
    P.first_deficient_regular_transfer_with_terminal_degree anchor origin units top tri large near
      G ontoG L short split
  have detect : Disjoint (prefixErrors P.W c) (physicalPrefixRestriction hbc).ker :=
    P.first_deficient_terminal_errors_visible tri origin top (by omega) near short
  have errors := physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix tri P.x P.W hbc
    detect L U M regU regM pen trans
  exact ⟨r,U,M,rows,pos,full,isUnitM,apart,piv,regU,regM,pen,trans,lower,errors⟩

end RKResearch.Certified.Graded.Chronological
