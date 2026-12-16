module

public import RKCert.ReviewedNative.Chronological.AnchoredBlockCoupling
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockCap
import Mathlib.Tactic.Abel

public section

/-! # Affine rational block equation with the exact error lift -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K] {n b c : ℕ}

/-- The base-changed physical head read is literal restriction. -/
theorem physicalPrefixRestriction_rationalRead (bc : b ≤ c)
    (v : PhysicalPrefix n c → RatFunc K) :
    rationalRead (physicalPrefixRestriction (K := K) (n := n) bc).toMatrix' v =
      v ∘ physicalPrefixInclusion bc := by
  funext i
  exact congrArg (fun A : Matrix (PhysicalPrefix n b) Unit (RatFunc K) => A i ())
    (physicalPrefixRestriction_map_mul (algebraMap K (RatFunc K)) bc
      (fun j (_ : Unit) => v j))

private theorem rationalRead_sub_apply {ι κ : Type*} [Fintype ι]
    (A B : Matrix κ ι K) (v : ι → RatFunc K) :
    rationalRead (A-B) v = rationalRead A v - rationalRead B v := by
  funext i
  simp only [Pi.sub_apply, rationalRead_apply_sum, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- An affine terminal pencil induces the true earlier pencil and
the exact corrected block equation. The correction is the linear
lift of the earlier error, not a new independent error term. -/
theorem physicalPrefix_rational_block_equation
    {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (L' : ((PhysicalPrefix n b → K) ⧸ prefixErrors W b) ≃ₗ[K] (κ' → K))
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (exactOn : ∀ w ∈ prefixErrors W c, E (physicalPrefixRestriction bc w) = w)
    (z : PhysicalPrefix n c → RatFunc K) :
    let h := physicalPrefixInclusion (n := n) bc
    let f := physicalIntervalInclusion (n := n) (c := c) b0
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let B := A.submatrix f f
    let B₀ := A.submatrix f h
    let B₁ := A.submatrix h h
    let C := diagonal (fun i : PhysicalInterval n b c => clk i.val)
    let C₁ := diagonal (fun i : PhysicalPrefix n b => clk i.val)
    let F := E.toMatrix'.submatrix f id
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    let D' := (L'.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
    let T' := (L'.toLinearMap.comp (prefixClock clk W b)).toMatrix'
    let u := z ∘ h
    let v := z ∘ f
    z ∈ rationalPencilKernel T D 0 →
    u ∈ rationalPencilKernel T' D' 0 ∧
    rationalRead C v - (RatFunc.X : RatFunc K) • rationalRead B v =
      rationalRead (F*C₁) u + (RatFunc.X : RatFunc K) • rationalRead (B₀-F*B₁) u := by
  classical
  intro h f A B B₀ B₁ C C₁ F D T D' T' u v pen
  let Ctot := diagonal (fun i : PhysicalPrefix n c => clk i.val)
  let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
  let Q' := (L'.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'
  let R := (physicalPrefixRestriction (K := K) (n := n) bc).toMatrix'
  let P := (((L'.toLinearMap).comp (prefixQuotientRestriction W bc)).comp L.symm.toLinearMap).toMatrix'
  let x : RatFunc K := RatFunc.X
  let err := rationalRead Ctot z - x • rationalRead A z
  have ⟨d,t⟩ : Q*A = D ∧ Q*Ctot = T := physicalPrefix_reads_as_products M clk W L
  have earlyReads : Q'*B₁ = D' ∧ Q'*C₁ = T' := physicalPrefix_reads_as_products M clk W L'
  have d' : Q'*B₁ = D' := earlyReads.1
  have t' : Q'*C₁ = T' := earlyReads.2
  have restrict : Q'*R = P*Q := (prefixReads_restrict_matrix M lower clk W bc L L').1
  have obs : rationalRead Q err = 0 := by
    change rationalRead Q (rationalRead Ctot z - x • rationalRead A z) = 0
    rw [map_sub,map_smul,← LinearMap.comp_apply,← rationalRead_mul,
      ← LinearMap.comp_apply,← rationalRead_mul,t,d]
    apply sub_eq_zero.mpr
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel T D 0 z).mp pen
  have primHead : rationalRead A z ∘ h = rationalRead B₁ u := by
    let τ := algebraMap K (RatFunc K)
    change ((A.map τ *ᵥ z) ∘ h) = B₁.map τ *ᵥ u
    exact physicalPrefix_mulVec_head bc b0 (A.map τ)
      (fun i j lt => by change τ (M i.val j.val) = 0; rw [lower i.val j.val lt,map_zero]) z
  have primLate : rationalRead A z ∘ f = rationalRead B₀ u + rationalRead B v := by
    let τ := algebraMap K (RatFunc K)
    funext i
    exact congrFun (physicalPrefix_mulVec_split bc b0 (A.map τ) z) (f i)
  have clockHead : rationalRead Ctot z ∘ h = rationalRead C₁ u := by
    funext i
    change rationalRead Ctot z (h i) = rationalRead C₁ u i
    rw [rationalRead_diagonal_apply,rationalRead_diagonal_apply]
    rfl
  have clockLate : rationalRead Ctot z ∘ f = rationalRead C v := by
    funext i
    change rationalRead Ctot z (f i) = rationalRead C v i
    rw [rationalRead_diagonal_apply,rationalRead_diagonal_apply]
    rfl
  have errHead : rationalRead R err = rationalRead C₁ u - x • rationalRead B₁ u := by
    rw [physicalPrefixRestriction_rationalRead]
    change (rationalRead Ctot z ∘ h) - x • (rationalRead A z ∘ h) = _
    rw [clockHead,primHead]
  have headPencil : u ∈ rationalPencilKernel T' D' 0 := by
    have eq : rationalRead Q' (rationalRead R err) = 0 := by
      rw [← LinearMap.comp_apply,← rationalRead_mul,restrict,rationalRead_mul,
        LinearMap.comp_apply,obs,map_zero]
    rw [errHead,map_sub,map_smul,← LinearMap.comp_apply,← rationalRead_mul,
      ← LinearMap.comp_apply,← rationalRead_mul,t',d'] at eq
    apply (mem_rationalPencilKernel T' D' 0 u).mpr
    simpa only [map_zero,add_zero] using sub_eq_zero.mp eq
  have lift := physicalPrefix_rational_error_reconstruct W bc L E exactOn err obs
  have errLate : rationalRead C v - x • (rationalRead B₀ u+rationalRead B v) =
      rationalRead F (rationalRead C₁ u - x • rationalRead B₁ u) := by
    have raw : err ∘ f = rationalRead C v - x • (rationalRead B₀ u+rationalRead B v) := by
      change (rationalRead Ctot z ∘ f) - x • (rationalRead A z ∘ f) = _
      rw [clockLate,primLate]
    have interp := congrArg (fun w => w ∘ f) lift.symm
    change err ∘ f = rationalRead F (rationalRead R err) at interp
    rwa [raw,errHead] at interp
  refine ⟨headPencil,?_⟩
  change rationalRead C v - x • rationalRead B v =
    rationalRead (F*C₁) u + x • rationalRead (B₀-F*B₁) u
  rw [rationalRead_sub_apply,rationalRead_mul,rationalRead_mul,
    LinearMap.comp_apply,LinearMap.comp_apply,smul_sub]
  rw [map_sub,map_smul,smul_add] at errLate
  calc
    _ = (rationalRead C v - (x • rationalRead B₀ u + x • rationalRead B v)) +
      x • rationalRead B₀ u := by abel
    _ = _ := by rw [errLate]; abel

end RKResearch.Certified.Graded.Chronological
