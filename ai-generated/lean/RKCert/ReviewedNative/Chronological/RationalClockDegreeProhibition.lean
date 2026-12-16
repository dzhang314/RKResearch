module

public import RKCert.ReviewedNative.Chronological.RationalClockRowJets
public import RKCert.ReviewedNative.Chronological.ProperClockEigenPairing
import Mathlib.Tactic.LinearCombination

public section

/-! # A guarded two-grade obstruction for the same rational clock transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Reverse

variable {K J β : Type*} [Field K] [Fintype J] [Fintype β] [DecidableEq β]

/-- An actual terminal clock transfer with the first-jet matching law
cannot admit a nonzero row with two grades of clock cancellation,
provided the scalar degree−2 is nonzero in the field. The row
need not be one of the rows defining the terminal leading plane. -/
theorem rational_clock_no_two_lower_grades
    (clk : J → K) (U V : Matrix J β K) (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree≤0)
    (ξ : K) (f : β → RatFunc K) (d : ℤ)
    (cap : ∀ i, f i=0 ∨ (f i).intDegree≤d)
    (peak : ∃ i, f i≠0 ∧ (f i).intDegree=d)
    (lowError : ∀ i, rationalGrowthBelow (rationalRowShift G f i-RatFunc.C ξ*f i) (d-1))
    (degreeGuard : (d:K)-2≠0) :
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective U.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (U*G₀) i j=clk i*U i j) →
    (∀ i j, ((V+(2:K) • U)*G₀+U*G₁) i j=clk i*V i j) →
    False := by
  intro G₀ G₁ inj unit lead jet
  let s := (RatFunc.X : RatFunc K)^(-d)
  let l : β → K := fun i => infinityResidue (s*f i)
  let v : β → K := fun i => infinityFirstJet (s*f i)
  have data : l≠0 ∧ l ᵥ* G₀=ξ • l ∧
      (v+(d:K) • l) ᵥ* G₀+l ᵥ* G₁=ξ • v :=
    rational_clock_row_two_jets G regG f ξ d cap peak lowError
  obtain ⟨l0,left,higher⟩ := data
  have ξ0 : ξ≠0 := by
    intro zero
    apply l0
    apply (Matrix.vecMul_injective_iff_isUnit.mpr unit)
    simpa only [zero,zero_smul,Matrix.zero_vecMul] using left
  have pair := proper_clock_left_eigen_pairing clk U G₀ inj lead ξ l left
  obtain ⟨z,eig,lz⟩ := pair.2 l0
  have unseen (i : J) (hi : clk i=ξ) :
      (U *ᵥ ((G₁ *ᵥ z)+(2*ξ) • z)) i=0 := by
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      proper_clock_first_jet_matching clk U V G₀ G₁ jet ξ z eig i hi,neg_mul,neg_add_cancel]
  have consequence := pair.1 _ unseen
  rw [map_add,map_smul,smul_eq_mul] at consequence
  have read : row l (G₁ *ᵥ z)=-(2*ξ)*row l z := by
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left consequence
  have sum := congrArg (fun w : β → K => w ⬝ᵥ z) higher
  simp only [add_dotProduct,← Matrix.dotProduct_mulVec,eig,dotProduct_smul,smul_dotProduct,
    smul_eq_mul] at sum
  change ξ*(row v z+(d:K)*row l z)+row l (G₁ *ᵥ z)=ξ*row v z at sum
  rw [read] at sum
  have zero : ((d:K)-2)*ξ*row l z=0 := by linear_combination sum
  exact (mul_ne_zero (mul_ne_zero degreeGuard ξ0) lz) zero

end RKResearch.Certified.Graded.Chronological
